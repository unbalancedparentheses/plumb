"""Census: digital-caliper output (`caliper_tx.pasm`) against an independent caliper reader."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import US, bit, boot, edges, push_schedule, run


def caliper_bytes(value: int, inch: bool) -> List[int]:
    """24-bit frame: 16-bit magnitude, bit 20 sign, bit 23 unit, as 3 bytes, low first."""
    flags = (0x10 if value < 0 else 0) | (0x80 if inch else 0)
    m = abs(value)
    return [m & 0xFF, m >> 8, flags]


def caliper_read(clk: List[int], data: List[int]) -> List[dict]:
    """Independent reader: DATA sampled on CLK rising edges, LSB first; a CLK pause
    of more than 200 us ends a frame, which must be 24 bits. Also checks DATA never changes within 1 us of a
    rising edge. Returns per frame the signed value, the unit and the bit period (cycles)."""
    rises = [t for t in edges(clk) if clk[t] == 1]
    for e in edges(data):
        assert all(abs(e - r) >= US for r in rises), f"DATA changes within 1 us of a CLK rise at {e}"
    frames, cur = [], []
    for k, t in enumerate(rises):
        if cur and t - cur[-1] > 200 * US:
            frames.append(cur)
            cur = []
        cur.append(t)
    if cur:
        frames.append(cur)
    out = []
    for f in frames:
        assert len(f) == 24, f"caliper frame of {len(f)} bits"
        b = [data[t] for t in f]
        mag = sum(v << i for i, v in enumerate(b[:16]))
        out.append({"value": -mag if b[20] else mag, "inch": bool(b[23]),
                    "periods": {y - x for x, y in zip(f, f[1:])}})
    return out


@cocotb.test()
async def test_census_caliper(dut):
    """Caliper output: three frames (12.34 mm, -5.67 mm, 1.2345 in) sent when the host asks.
    Checks the values, sign and unit flags, the 13 us bit period and DATA setup before CLK."""
    meas = [(1234, False), (-567, False), (2469, True)]
    data = [caliper_bytes(v, i) for v, i in meas]
    h = await boot(dut, {0: "caliper_tx"}, host={0: data[0]}, stream=True)
    try:
        pushes = {}
        for k, fr in enumerate(data[1:]):
            pushes.update(push_schedule(0, fr, 40000 * (k + 1), 100))
        tr = await run(h, 40000 * 2 + 17000, pushes=pushes)
        got = caliper_read(bit(tr, "uo", 0), bit(tr, "uo", 1))
        assert [(g["value"], g["inch"]) for g in got] == meas, f"caliper frames {got}"
        assert all(g["periods"] == {650} for g in got), f"bit periods {[g['periods'] for g in got]}"
        dut._log.info(f"PASS test_census_caliper: {[(g['value'], g['inch']) for g in got]}, 13 us bits")
    finally:
        h.close()
