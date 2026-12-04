"""Census: STEP/DIR stepper controller (`stepper_motor.pasm`) against an independent driver model."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import bit, boot, run

NS = 20  # ns per cycle


class StepDirDriver:
    """Independent stepper driver input stage, with the DRV8825 datasheet limits (the strictest
    of the common parts): STEP high >= 1.9 us and low >= 1.9 us, DIR setup >= 650 ns before and
    hold >= 650 ns after each rising STEP edge. Counts the position (+1 forward, DIR = 1)."""

    def __init__(self):
        self.pos = 0
        self.positions: List[int] = []
        self.rises: List[int] = []
        self.highs: List[int] = []
        self.lows: List[int] = []
        self.dir_setup: List[int] = []
        self.dir_hold: List[int] = []

    def feed(self, step: List[int], dirn: List[int]) -> None:
        dir_edges = [t for t in range(1, len(dirn)) if dirn[t] != dirn[t - 1]]
        last_fall = None
        for t in range(1, len(step)):
            if step[t - 1] == 0 and step[t] == 1:
                if last_fall is not None:
                    self.lows.append((t - last_fall) * NS)
                prev = [e for e in dir_edges if e <= t]
                nxt = [e for e in dir_edges if e > t]
                self.dir_setup.append((t - prev[-1]) * NS if prev else 10**9)
                self.dir_hold.append((nxt[0] - t) * NS if nxt else 10**9)
                self.pos += 1 if dirn[t] else -1
                self.positions.append(self.pos)
                self.rises.append(t)
                rise = t
            elif step[t - 1] == 1 and step[t] == 0 and self.rises:
                self.highs.append((t - rise) * NS)
                last_fall = t


@cocotb.test()
async def test_census_stepper_motor(dut):
    """Three moves: 5 steps forward, 3 back, 2 forward, at 10,000 steps/s. The driver model
    checks the step count and direction of every step (final position +4), the STEP high and low
    times and the DIR setup and hold times against the DRV8825 limits, and the 100 us period."""
    moves = [0x85, 0x03, 0x82]
    h = await boot(dut, {0: "stepper_motor"}, host={0: moves})
    try:
        tr = await run(h, 10 * 5000 + 3 * 300 + 400)
        step, dirn = bit(tr, "uo", 0), bit(tr, "uo", 1)
        d = StepDirDriver()
        d.feed(step, dirn)
        assert d.positions == [1, 2, 3, 4, 5, 4, 3, 2, 3, 4], f"positions {d.positions}"
        assert min(d.highs) >= 1900 and min(d.lows) >= 1900, f"STEP high {set(d.highs)} low {set(d.lows)} ns"
        assert min(d.dir_setup) >= 650 and min(d.dir_hold) >= 650, f"DIR setup {min(d.dir_setup)} hold {min(d.dir_hold)} ns"
        periods = {b - a for a, b in zip(d.rises, d.rises[1:])}
        within = {d.rises[i + 1] - d.rises[i] for i in (0, 1, 2, 3, 5, 6, 8)}
        assert within == {5000}, f"step periods within a move {within} cycles"
        dut._log.info(
            f"PASS test_census_stepper_motor: positions {d.positions}, high {set(d.highs)} ns, "
            f"DIR setup {min(d.dir_setup)} ns, periods {sorted(periods)} cycles"
        )
    finally:
        h.close()
