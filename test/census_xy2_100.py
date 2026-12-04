"""Census: XY2-100 galvanometer transmitter (`xy2_100_tx.pasm`) against an independent receiver."""
from __future__ import annotations

from typing import List, Tuple

import cocotb

from census_common import bit, boot, edges, push_schedule, run


def xy2_host_bytes(x: int, y: int) -> List[int]:
    """The 16 position bits of both axes as (X, Y) pairs, MSB first, 4 pairs per byte."""
    pairs = [b for k in range(15, -1, -1) for b in ((x >> k) & 1, (y >> k) & 1)]
    return [sum(pairs[i + j] << (7 - j) for j in range(8)) for i in range(0, 32, 8)]


def xy2_receive(clk: List[int], sync: List[int], xs: List[int], ys: List[int]) -> Tuple[List[Tuple[int, int]], int]:
    """Independent XY2-100 receiver: samples SYNC, X and Y on CLOCK falling edges; a frame is the
    20 bits ending with the bit where SYNC is 0. Checks the control bits 0 0 1 (16-bit position),
    even parity over all 20 bits on each axis, SYNC = 1 on bits 1..19, the 2 MHz clock (period
    500 ns, both phases >= 200 ns), and that SYNC/X/Y change only in the first 100 ns after a
    rising edge (so they are settled >= 140 ns before the falling edge that samples them)."""
    falls = [t for t in edges(clk) if clk[t] == 0]
    rises = [t for t in edges(clk) if clk[t] == 1]
    per = {b - a for a, b in zip(rises, rises[1:]) if b - a < 100}
    assert per == {25}, f"CLOCK periods {per} cycles (2 MHz = 25)"
    highs = {f - r for r in rises for f in falls if 0 < f - r < 25}
    assert min(highs) >= 10 and 25 - max(highs) >= 10, f"CLOCK high {highs} cycles"
    for w in (sync, xs, ys):
        for e in edges(w, rises[0]):
            r = max(x for x in rises if x <= e)
            assert e - r <= 5, f"line change {e - r} cycles after the rising edge"
    frames = []
    bits: List[Tuple[int, int, int]] = []
    for t in falls:
        bits.append((sync[t], xs[t], ys[t]))
        if sync[t] == 0:
            fr = bits[-20:]
            assert len(fr) == 20 and all(s == 1 for s, _, _ in fr[:19]), f"SYNC pattern {[s for s, _, _ in bits]}"
            vals = []
            for ax in (1, 2):
                b = [f[ax] for f in fr]
                assert b[:3] == [0, 0, 1], f"control bits {b[:3]}"
                assert sum(b) % 2 == 0, f"parity error on axis {ax}"
                vals.append(sum(v << (15 - i) for i, v in enumerate(b[3:19])))
            frames.append(tuple(vals))
            bits = []
    return frames, min(highs)


@cocotb.test()
async def test_census_xy2_100(dut):
    """XY2-100: five back-to-back 16-bit position frames for X and Y, streamed by the host, then
    the clock stops. Checks positions, control bits, both parities, SYNC and the 2 MHz timing."""
    pos = [(0x0000, 0xFFFF), (0x8000, 0x7FFF), (0x1234, 0xFEDC), (0xAAAA, 0x5555), (0x0001, 0x8001)]
    data = [b for x, y in pos for b in xy2_host_bytes(x, y)]
    h = await boot(dut, {0: "xy2_100_tx"}, host={0: data[:4]}, stream=True)
    try:
        tr = await run(h, 500 * 6 + 200, pushes=push_schedule(0, data[4:], 250, 125))
        frames, high = xy2_receive(*(bit(tr, "uo", k) for k in range(4)))
        assert frames == pos, f"XY2-100 frames {[(hex(x), hex(y)) for x, y in frames]}"
        c = bit(tr, "uo", 0)
        rises = [t for t in edges(c) if c[t] == 1]
        assert rises[-1] - rises[0] == 25 * (20 * len(pos) - 1), "frames not back to back"
        dut._log.info(f"PASS test_census_xy2_100: {[(hex(x), hex(y)) for x, y in frames]}, CLOCK high {high} cycles")
    finally:
        h.close()
