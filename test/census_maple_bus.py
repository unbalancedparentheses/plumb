"""Census: SEGA Maple bus frame sender (`maple_host.pasm`) against an independent receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import boot, push_schedule, run


class MapleReceiver:
    """Independent Maple bus receiver, written from the published descriptions of the bus
    (M. Comstedt's Dreamcast notes): lines idle high. Start pattern: SDCKA low, SDCKB falls 4
    times, SDCKA rises. Then data, MSB first, the lines alternating: on an SDCKA fall the bit is
    SDCKB, on an SDCKB fall it is SDCKA. End pattern: with SDCKB low SDCKA falls twice, then
    both return high. The first byte gives the number of 32-bit data words n; a frame is
    4 (n + 1) bytes plus a checksum byte, the XOR of all of them. Records the time of every
    clock fall to measure the bit rate."""

    def __init__(self):
        self.prev = (1, 1)
        self.t = 0
        self.state = "idle"
        self.bfalls = 0
        self.bits: List[int] = []
        self.end_cand = False
        self.frames: List[dict] = []
        self.sample_t: List[int] = []
        self.errors: List[str] = []

    def step(self, a: int, b: int) -> None:
        pa, pb = self.prev
        t = self.t
        if self.state == "idle":
            if pa and not a and b:
                self.state, self.bfalls = "start", 0
        elif self.state == "start":
            if pb and not b:
                self.bfalls += 1
            if a and not pa:
                if self.bfalls == 4 and b:
                    self.state, self.bits, self.sample_t, self.end_cand = "data", [], [], False
                else:
                    self.errors.append(f"t={t}: start pattern with {self.bfalls} SDCKB pulses")
                    self.state = "idle"
        elif self.state == "data":
            odd = len(self.bits) % 2 == 1
            if pa and not a:  # SDCKA fall: the bit is SDCKB
                if not odd:
                    self.end_cand = not b and len(self.bits) % 8 == 0
                    self.bits.append(b)
                    self.sample_t.append(t)
                elif self.end_cand and not b:  # second SDCKA fall with SDCKB low
                    self.bits.pop()
                    self.sample_t.pop()
                    self.state = "end"
                else:
                    self.errors.append(f"t={t}: SDCKA fell out of turn")
            elif pb and not b:  # SDCKB fall: the bit is SDCKA
                if odd:
                    self.bits.append(a)
                    self.sample_t.append(t)
                    self.end_cand = False
                elif not (self.bits == [] and a):  # only the first data setup may fall
                    self.errors.append(f"t={t}: SDCKB fell out of turn")
        elif self.state == "end":
            if a and b:
                by = [sum(x << (7 - k) for k, x in enumerate(self.bits[i:i + 8])) for i in range(0, len(self.bits), 8)]
                cks = 0
                for x in by[:-1]:
                    cks ^= x
                self.frames.append({"bytes": by, "len_ok": len(by) == 4 * (by[0] + 1) + 1,
                                    "cks_ok": cks == by[-1], "bit_rate": self._rate()})
                self.state = "idle"
        self.prev = (a, b)
        self.t += 1

    def _rate(self) -> float:
        d = [b - a for a, b in zip(self.sample_t, self.sample_t[1:])]
        return min(d), max(d)


@cocotb.test()
async def test_census_maple_bus(dut):
    """Two frames: a device-info request (command 1, to the controller on port A, no data words)
    and a frame with one data word. The receiver must see valid start and end patterns, the
    exact bytes, the right length and the checksum the firmware computed."""
    f1 = [0x00, 0x00, 0x20, 0x01]                         # n=0, source host, dest port A, cmd 1
    f2 = [0x01, 0x00, 0x20, 0x09, 0x00, 0x00, 0x00, 0x01]  # n=1, cmd 9 (get condition), func 1
    rx = MapleReceiver()
    h = await boot(dut, {2: "maple_host"}, stream=True)
    try:
        def peer(t, uo, uio_out, uio_oe):
            a = (uio_out & 1) if uio_oe & 1 else 1
            b = ((uio_out >> 1) & 1) if uio_oe & 2 else 1
            rx.step(a, b)
            return 0, a | (b << 1)

        pushes = push_schedule(2, f1, 10, 250)
        pushes.update(push_schedule(2, f2, 1500, 250))
        await run(h, 4500, peer=peer, pushes=pushes, uio_in=3)
        assert [f["bytes"][:-1] for f in rx.frames] == [f1, f2], f"frames {rx.frames} state {rx.state} bits {len(rx.bits)} errors {rx.errors[:4]}"
        assert all(f["len_ok"] and f["cks_ok"] for f in rx.frames), rx.frames
        assert not rx.errors, rx.errors[:5]
        dut._log.info(f"PASS test_census_maple_bus: {rx.frames} ({h.cycle} cycles)")
    finally:
        h.close()
