"""Census: RC servo PWM (`servo_pwm.pasm`), four channels, checked against the servo convention."""
from __future__ import annotations

from typing import Dict, List

import cocotb

from census_common import US, bit, boot, push_schedule, run, runs


def servo_pulses(wave: List[int]) -> List[tuple]:
    """(rise cycle, high width in cycles) of every complete pulse."""
    return [(s, n) for lvl, s, n in runs(wave) if lvl == 1 and s > 0 and s + n < len(wave)]


@cocotb.test()
async def test_census_servo_pwm(dut):
    """Two 50 Hz frames on four channels (widths 1.0, 1.5, 2.0 and a clamped 2.0 ms, then
    2.0, 1.0, 1.2, 1.8 ms). Checks, per channel: one pulse per frame, a period of exactly
    20.000 ms (50 Hz), each width = 1.000 ms + 4 us x v within the servo range 1.0..2.0 ms, and
    that the channel pulses do not overlap. (1.47 M cycles: the end of frame 2.)"""
    frames = [[0, 125, 250, 255], [250, 0, 50, 200]]
    h = await boot(dut, {0: "servo_pwm"}, host={0: frames[0]}, stream=True)
    try:
        pushes: Dict[int, int] = {}
        for f in (1,):
            pushes.update(push_schedule(0, frames[f], 1_000_000 * (f - 1) + 400_000, 20_000))
        tr = await run(h, 1_470_000, pushes=pushes)
        widths: Dict[int, List[float]] = {}
        for ch in range(4):
            p = servo_pulses(bit(tr, "uo", ch))
            assert len(p) == 2, f"channel {ch}: {len(p)} pulses"
            periods = {b[0] - a[0] for a, b in zip(p, p[1:])}
            assert periods == {1_000_000}, f"channel {ch} periods {periods} cycles"
            want = [50_000 + 200 * min(fr[ch], 250) for fr in frames]
            assert [n for _, n in p] == want, f"channel {ch} widths {[n for _, n in p]}, want {want}"
            assert all(1000 <= n / US <= 2000 for _, n in p)
            widths[ch] = [n / US for _, n in p]
        assert all(bin(uo & 0xF).count("1") <= 1 for uo, _, _ in tr), "two channels high at once"
        dut._log.info(f"PASS test_census_servo_pwm: widths (us) {widths}, period 20.000 ms ({h.cycle} cycles)")
    finally:
        h.close()
