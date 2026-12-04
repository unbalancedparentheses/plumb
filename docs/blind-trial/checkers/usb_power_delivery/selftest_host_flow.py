"""Dry run of the checker's host flow against a fake chip, with no simulator and no firmware.

The fake chip is a cycle model of what INTERFACE.md promises (SPI loader, lane FIFOs, live
streaming, the BMC frame and its timing, the reply status). It only exists to test the
checker's own driver before the implementer's programs are available: scheduling of the
streamed pushes, reply timing, status reads. With `fault=...` it breaks one promise, and the
checker must notice.

Run: `python3 selftest_host_flow.py` in this directory.
"""

from __future__ import annotations

import asyncio
import os
import sys
from collections import deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import pd_host as H  # noqa: E402
import pd_sink as K  # noqa: E402
import pd_spec as S  # noqa: E402


class FakeChip:
    def __init__(self, fault: str = ""):
        self.fault = fault
        self.sh = 0
        self.nbits = 0
        self.prev_sclk = 0
        self.stream_en = False
        self.lane_en = 0
        self.fifo = {i: deque(maxlen=4) for i in range(4)}
        self.host_tx = [0, 0, 0, 0]
        self.rb = 0
        self.frame = None
        self.lvl = 0
        self.oe = 0
        self.rx = None  # uio_in samples after a frame that asked for a reply
        self.count = 0

    def _commit(self, w: int) -> None:
        op = w >> 28
        if op == 2:
            self.lane_en = w & 0xF
        elif op == 5:
            self.fifo[(w >> 24) & 3].append(w & 0xFF)
        elif op == 7:
            self.rb = w & 3
        elif op == 8:
            self.stream_en = bool(w & 1)

    def _spi(self, ui: int) -> None:
        cfg, sclk, mosi = (ui >> 7) & 1, (ui >> 6) & 1, (ui >> 5) & 1
        if cfg or self.stream_en:
            if sclk and not self.prev_sclk:
                self.sh = ((self.sh << 1) | mosi) & 0xFFFFFFFF
                self.nbits += 1
                if self.nbits == 32:
                    self._commit(self.sh)
                    self.nbits = 0
        else:
            self.nbits = 0
        self.prev_sclk = sclk

    def _rx_status(self) -> int:
        smp = self.rx or []
        e = [i for i in range(1, len(smp)) if smp[i] != smp[i - 1]]
        if len(e) < 10:
            return 0xFF
        lo, hi = max(0, e[0] - 20), e[-1] + 60
        trace = [(smp[i] if i < len(smp) else 0, 1 if lo <= i < hi else 0) for i in range(hi + 20)]
        r = K.analyze(trace, expect_power_role=None, check_content=False)
        if r.msg is None or not r.crc_ok or len(r.msg) != 2:
            return 0xFF
        return (int.from_bytes(r.msg, "little") >> 8) & 0xF

    def _run(self, uio_in: int) -> None:
        f = self.frame
        if self.rx is not None and f is None:
            self.rx.append(uio_in & 1)
        if f is None:
            if self.lane_en & 0b1110 == 0b1110 and self.fifo[3]:
                n = self.fifo[3].popleft()
                want_rx = bool(self.lane_en & 1) and bool(self.fifo[1])
                if want_rx:
                    self.fifo[1].popleft()
                bits = [i & 1 for i in range(64)]
                for k in S.SOP_SET:
                    bits += S.sym_bits(k)
                self.frame = f = {"t": 0, "n": n, "bits": bits, "msg": b"", "rx": want_rx,
                                  "t0": 34, "end": None}
                self.rx = None
            return
        t, t0 = f["t"], f["t0"]
        n = f["n"]
        k = (t - t0 - 20) // H.IF_BIT - 83
        if t >= t0 + 20 and (t - t0 - 20) % H.IF_BIT == 0 and k >= 0 and k % 10 == 0 and k // 10 < n:
            if not self.fifo[3]:
                raise AssertionError(f"fake chip: byte {k // 10} not in the FIFO at t={t}")
            b = self.fifo[3].popleft()
            f["msg"] += bytes([b])
            f["bits"] += S.sym_bits(S.DATA_5B[b & 0xF]) + S.sym_bits(S.DATA_5B[b >> 4])
            if len(f["msg"]) == n:
                crc = bytearray(S.crc_bytes(f["msg"]))
                if self.fault == "crc":
                    crc[0] ^= 1
                for c in bytes(crc):
                    f["bits"] += S.sym_bits(S.DATA_5B[c & 0xF]) + S.sym_bits(S.DATA_5B[c >> 4])
                f["bits"] += S.sym_bits(S.EOP)
        B = 84 + 10 * n + 45
        if t == t0 - 28:
            self.oe, self.lvl = 1, 0
        if t >= t0:
            j, ph = divmod(t - t0, H.IF_BIT)
            if j < B:
                if ph == 0 and not (self.fault == "boundary" and j == 100):
                    self.lvl ^= 1
                if ph == 83 and f["bits"][j]:
                    self.lvl ^= 1
            T = t0 + H.IF_BIT * B
            if t == T:
                self.lvl ^= 1
                f["end"] = T + (H.IF_RELEASE_HIGH if self.lvl else H.IF_RELEASE_LOW)
                if self.fault == "hold":
                    f["end"] = T + 30
            if f["end"] is not None:
                if t == T + 166 and self.lvl:
                    self.lvl = 0
                if t == f["end"]:
                    self.oe = 0
                    self.count += 1
                    self.host_tx[2] = self.count & 0xFF
                    if f["rx"]:
                        self.rx = []
                        self.host_tx[0] = 0xFE
                    self.frame = None
                    return
        f["t"] += 1

    async def step(self, rst_n: int, ui: int, uio_in: int):
        cfg = (ui >> 7) & 1
        if cfg and self.rx is not None:
            self.host_tx[0] = self._rx_status()
            self.rx = None
        self._spi(ui)
        if not cfg:
            self._run(uio_in)
            return 0, self.lvl & self.oe, self.oe
        return self.host_tx[self.rb], 0, 0


async def flow(fault: str = "", rx: bool = True, quiet: bool = False):
    chip = FakeChip(fault)
    host = H.PdHost(chip.step)
    log = (lambda s: None) if quiet else print
    await host.setup({lane: [0] * 4 for lane in range(4)}, rx=rx)
    errs = await H.run_tx_suite(host, log)
    if rx:
        errs += await H.run_rx_suite(host, log)
    return errs, host.cycle


def main():
    errs, cycles = asyncio.run(flow())
    assert not errs, "\n".join(errs)
    print(f"dry run PASS: {len(H.tx_messages())} TX frames + {len(H.RX_CASES)} reply cases, "
          f"{cycles} cycles, no violations")
    for fault, rule in (("crc", "crc32"), ("boundary", "bmc"), ("hold", "tHoldLowBMC")):
        e, _ = asyncio.run(flow(fault, rx=False, quiet=True))
        assert any(rule in x for x in e), f"fault {fault} not caught: {e[:3]}"
        print(f"dry run with fake-chip fault '{fault}': caught ({len(e)} errors, first: "
              f"{e[0].splitlines()[0]} / {e[0].splitlines()[1].strip() if len(e[0].splitlines()) > 1 else ''})")


def test_dry_run():
    main()


if __name__ == "__main__":
    main()
