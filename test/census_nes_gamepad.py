"""Census: NES console side (`nes_gamepad.pasm`) against an independent CD4021 controller model."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import US, boot, run
from rp2350_loader import make_host_rx_cmd


class NesPad:
    """Independent NES standard controller: a CD4021 8-bit parallel-in shift register. While
    P/S (LATCH) is high the buttons are loaded and Q8 (DATA) shows A; with LATCH low each CLK
    rising edge shifts the next button out (B, Select, Start, Up, Down, Left, Right), then 1s
    (serial input tied high). Buttons are active low. DATA changes `tpd` cycles after the event
    (250 ns). Checks the 4021's minimum pulse widths (P/S and CLK >= 160 ns at 5 V) and records
    LATCH and CLK timing so the test can compare it with the console's (12 us, 6 us)."""

    def __init__(self, buttons: int, tpd: int = 13):
        self.buttons, self.tpd = buttons, tpd
        self.t = 0
        self.reg = 0xFF
        self.prev = (0, 1)
        self.q = 1
        self.sched: List[tuple] = []
        self.latch_rise = self.clk_edge = -10**9
        self.latch_us: List[float] = []
        self.clk_low_us: List[float] = []
        self.clk_high_us: List[float] = []
        self.latch_to_clk_us: List[float] = []
        self.latch_fall = None
        self.errors: List[str] = []

    def step(self, latch: int, clk: int) -> int:
        t = self.t
        pl, pc = self.prev
        if latch and not pl:
            self.latch_rise = t
        if latch:
            self.reg = self.buttons
            self.sched.append((t + self.tpd, (self.reg >> 7) & 1))
        if pl and not latch:
            w = t - self.latch_rise
            self.latch_us.append(w / US)
            if w < 8:
                self.errors.append(f"P/S pulse {w * 20} ns")
            self.latch_fall = t
        if pc and not clk:
            if self.latch_fall is not None:
                self.latch_to_clk_us.append((t - self.latch_fall) / US)
                self.latch_fall = None
            self.clk_high_us.append((t - self.clk_edge) / US)
            self.clk_edge = t
        if clk and not pc:
            self.clk_low_us.append((t - self.clk_edge) / US)
            if t - self.clk_edge < 8:
                self.errors.append(f"CLK low {(t - self.clk_edge) * 20} ns")
            self.clk_edge = t
            if not latch:
                self.reg = ((self.reg << 1) | 1) & 0xFF
                self.sched.append((t + self.tpd, (self.reg >> 7) & 1))
        while self.sched and self.sched[0][0] <= t:
            self.q = self.sched.pop(0)[1]
        self.prev = (latch, clk)
        self.t += 1
        return self.q


@cocotb.test()
async def test_census_nes_gamepad(dut):
    """Three polls: A + Start, Up + Left, nothing pressed. The console must read each state
    exactly, with NES timing: LATCH 12 us, first CLK 6 us after it, CLK 6 us low / 6 us high."""
    states = [0x6F, 0xF5, 0xFF]  # active low: A=bit 7 ... Right=bit 0
    pad = NesPad(0xFF)
    h = await boot(dut, {2: "nes_gamepad"})
    try:
        def peer(t, uo, uio_out, uio_oe):
            return 0, pad.step(uio_out & 1, (uio_out >> 1) & 1) << 2

        got = []
        for s in states:
            pad.buttons = s
            await h.send_cmd(make_host_rx_cmd(2, 0x01))
            await run(h, 6000, peer=peer, uio_in=pad.q << 2)
            got.append(await h.read_host_tx(2))
        assert got == states, f"read {[hex(g) for g in got]}, buttons {[hex(s) for s in states]}"
        assert set(pad.latch_us) == {12.0}, pad.latch_us
        assert set(pad.latch_to_clk_us) == {6.0}, pad.latch_to_clk_us
        assert set(pad.clk_low_us) == {6.0} and len(pad.clk_low_us) == 24, pad.clk_low_us
        assert all(x == 6.0 for i, x in enumerate(pad.clk_high_us) if i % 8 != 0), pad.clk_high_us
        assert not pad.errors, pad.errors
        dut._log.info(f"PASS test_census_nes_gamepad: {[hex(g) for g in got]} ({h.cycle} cycles)")
    finally:
        h.close()
