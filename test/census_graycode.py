"""Census: 4-bit Gray-code encoder emulator (`graycode.pasm`) against an independent reader."""
from __future__ import annotations

import cocotb

from census_common import boot, run


def gray_to_bin(g: int) -> int:
    b = 0
    while g:
        b ^= g
        g >>= 1
    return b


@cocotb.test()
async def test_census_graycode(dut):
    """Three moves: 20 steps up (past a full turn), 7 down, 3 up, one step per 20 us. The reader
    samples the four lines every cycle and requires: exactly one line changes per step (the Gray
    property, so no false position is ever readable), every step is +/-1 position modulo 16 in
    the commanded direction, the code is stable for 20 us between steps, and the unwrapped count
    ends at +16."""
    h = await boot(dut, {0: "graycode"}, host={0: [0x94, 0x07, 0x83]})
    try:
        tr = await run(h, 30 * 1000 + 400)
        codes = [p[0] & 0xF for p in tr]
        oes = {(p[0] >> 4) for p in tr[5:]}
        count, steps, changes = 0, [], []
        for t in range(1, len(codes)):
            a, b = codes[t - 1], codes[t]
            if a != b:
                assert bin(a ^ b).count("1") == 1, f"{a:04b} -> {b:04b} changes more than one line at {t}"
                d = (gray_to_bin(b) - gray_to_bin(a)) % 16
                assert d in (1, 15), f"step {a:04b} -> {b:04b} is not +/-1"
                steps.append(1 if d == 1 else -1)
                count += steps[-1]
                changes.append(t)
        assert steps == [1] * 20 + [-1] * 7 + [1] * 3, f"steps {steps}"
        assert count == 16
        dwell = {b - a for a, b in zip(changes, changes[1:])}
        assert min(dwell) >= 1000, f"code stable for {sorted(dwell)} cycles"
        dut._log.info(f"PASS test_census_graycode: {len(steps)} steps, count {count}, dwell {sorted(dwell)} cycles, uo[7:4] {oes}")
    finally:
        h.close()
