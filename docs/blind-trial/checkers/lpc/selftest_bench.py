"""Self-test of the cocotb test's flow (byte pushes, cfg-mode entry, stall wait, status and
data readback, scoreboard) without the chip: `FakeChip` stands in for LockstepHarness. It
decodes the host SPI commands of docs/ISA.md section 5 and behaves as INTERFACE.md describes
the LPC host (FIFO bytes in, status on lane 2, data on lane 3, cfg mode floats the pads and
pauses the host), with `lpc_ref_host.RefHost` producing the wire.

Run (needs cocotb importable, e.g. inside `nix develop`): python3 selftest_bench.py
"""
from __future__ import annotations

import asyncio
import logging
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import test_blind_lpc_checker as T  # noqa: E402
from lpc_peripheral import Req  # noqa: E402
from lpc_ref_host import RefHost  # noqa: E402

LEN = {0x00: 3, 0x20: 4, 0x40: 5, 0x60: 6}


class FakeChip:
    def __init__(self, seed: int = 0, fault=None):
        self.cycle = 0
        self.enable_golden = False
        self.host = RefHost(seed=seed, fault=fault, idle_clocks=False)
        self.fifo, self.buf = [], []
        self.sr = self.nbits = self.prev_sclk = 0
        self.rb_lane = 0
        self.tx = {0: 0, 1: 0, 2: 0, 3: 0}
        self.running = False
        self.nres = 0
        self.lost = 0

    async def reset(self, cycles: int = 3) -> None:
        self.cycle += cycles

    def close(self) -> None:
        pass

    def _exec(self, w: int) -> None:
        op = w >> 28
        if op == 0x2:
            self.running = (w & 0b1100) == 0b1100
        elif op == 0x5 and (w >> 24) & 3 == 2:
            if len(self.fifo) < 4:
                self.fifo.append(w & 0xFF)
            else:
                self.lost += 1
        elif op == 0x7:
            self.rb_lane = w & 3

    async def step(self, rst_n: int, ui: int, uin: int):
        self.cycle += 1
        if ui & 0x80:
            sclk, mosi = (ui >> 6) & 1, (ui >> 5) & 1
            if sclk and not self.prev_sclk:
                self.sr = ((self.sr << 1) | mosi) & 0xFFFFFFFF
                self.nbits += 1
                if self.nbits == 32:
                    self._exec(self.sr)
                    self.nbits = 0
            self.prev_sclk = sclk
            return self.tx[self.rb_lane], 0, 0
        self.nbits = self.prev_sclk = 0
        if not self.running:
            return 0, 0, 0
        if self.fifo:
            self.buf.append(self.fifo.pop(0))
        if self.buf and len(self.buf) >= LEN[self.buf[0]]:
            b, self.buf = self.buf[:LEN[self.buf[0]]], self.buf[LEN[self.buf[0]]:]
            kind = "io" if b[0] & 0x40 == 0 else "mem"
            n = 2 if kind == "io" else 4
            addr = int.from_bytes(bytes(b[1:1 + n]), "big")
            self.host.queue.append(Req(kind, bool(b[0] & 0x20), addr, b[-1] if b[0] & 0x20 else 0))
            self.tx[2] = 0x00
        out, oe = self.host.step(uin)
        if len(self.host.results) > self.nres:
            self.nres = len(self.host.results)
            status, data = self.host.results[-1]
            if data is not None:
                self.tx[3] = data
            self.tx[2] = status
        return 0, out, oe


class Dut:
    _log = logging.getLogger("lpc-bench-selftest")


def run(cases, fault=None):
    chip = FakeChip(seed=7, fault=fault)
    asyncio.run(T.run_list(Dut(), chip, {2: [0], 3: [0]}, cases))
    assert chip.lost == 0, f"{chip.lost} bytes pushed into a full FIFO"
    return chip


def main() -> int:
    logging.basicConfig(level=logging.WARNING)
    fails = 0
    for name, cases in (("directed", T.directed_cases()), ("random", T.random_cases())):
        try:
            chip = run(cases)
            print(f"bench {name}: {len(cases)} LPC cycles, {chip.cycle} chip cycles -> PASS")
        except AssertionError as e:
            fails += 1
            print(f"bench {name}: FAIL {e}")
    # Negative controls: a broken host must fail the test.
    for fault, cases in (("rdata_msn_first", [(Req("io", False, 0x81), T.Plan())]),
                         ("tar2_driven", [(Req("io", False, 0x81), T.Plan())]),
                         ("addr_lsn_first", [(Req("mem", True, 0x12345678, 1), T.Plan())])):
        try:
            run(cases, fault=fault)
            fails += 1
            print(f"bench negative control {fault}: FAIL (test passed)")
        except AssertionError as e:
            print(f"bench negative control {fault}: PASS (test fails: {str(e).splitlines()[1].strip()})")
    print("BENCH SELFTEST", "PASS" if not fails else f"FAIL ({fails})")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
