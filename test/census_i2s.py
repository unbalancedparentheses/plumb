"""Census: I2S transmitter (`i2s_tx.pasm`) against an independent I2S receiver."""
from __future__ import annotations

from typing import List, Tuple

import cocotb

from census_common import bit, boot, edges, push_schedule, run

CELL = 35  # cycles per SCK period


def i2s_receive(sck: List[int], ws: List[int], sd: List[int]) -> Tuple[List[Tuple[str, int, int]], dict]:
    """Independent I2S receiver (Philips I2S spec): samples WS and SD on every SCK rising edge,
    MSB first; a WS change marks the LSB of the current word, and the next bit is the MSB of the
    word for channel WS (0 = left). Words before the first WS change are partial and dropped.
    Also checks the transmitter timing: SCK high and low >= 0.35 T, every SD/WS change at most
    0.8 T after the SCK falling edge before it and at least 0.2 T before the next rising edge
    (and never at a rising edge). Returns the words (channel, bits, value) and the timing."""
    rises = [t for t in edges(sck) if sck[t] == 1]
    falls = [t for t in edges(sck) if sck[t] == 0]
    periods = {b - a for a, b in zip(rises, rises[1:])}
    assert len(periods) == 1, f"SCK periods {periods}"
    T = periods.pop()
    highs = {f - r for r in rises for f in falls if 0 < f - r <= T}
    lows = {r - f for f in falls for r in rises if 0 < r - f <= T}
    assert min(highs) >= 0.35 * T and min(lows) >= 0.35 * T, f"SCK high {highs} low {lows} cycles, T {T}"
    for name, w in (("SD", sd), ("WS", ws)):
        for e in edges(w, rises[0]):
            f = max(x for x in falls if x <= e)
            r = min((x for x in rises if x > e), default=None)
            assert e - f <= 0.8 * T, f"{name} changes {e - f} cycles after SCK falls (> 0.8 T)"
            if r is not None:
                assert r - e >= 0.2 * T, f"{name} changes {r - e} cycles before SCK rises (< 0.2 T)"
    words = []
    cur: List[int] = []
    chan = None
    for k, t in enumerate(rises):
        cur.append(sd[t])
        if k > 0 and ws[t] != ws[rises[k - 1]]:
            if chan is not None:
                words.append(("L" if chan == 0 else "R", len(cur), sum(b << (len(cur) - 1 - i) for i, b in enumerate(cur))))
            cur, chan = [], ws[t]
    return words, {"T": T, "high": min(highs), "low": min(lows)}


@cocotb.test()
async def test_census_i2s(dut):
    """I2S, 16-bit stereo at 44.64 kHz: six frames streamed by the host, then silence. Checks
    every word's channel, length and value, and the SCK/WS/SD timing of the I2S spec."""
    frames = [(0x1234, 0xABCD), (0x8001, 0x7FFE), (0x00FF, 0xFF00), (0x5555, 0xAAAA),
              (0xFFFF, 0x0000), (0x0F0F, 0xC3C3)]
    data = [b for l, r in frames for w in (l, r) for b in (w >> 8, w & 0xFF)]
    h = await boot(dut, {0: "i2s_tx"}, host={0: data[:4]}, stream=True)
    try:
        tr = await run(h, CELL * 32 * 8 + 200, pushes=push_schedule(0, data[4:], 300, 8 * CELL))
        sck, ws, sd = bit(tr, "uo", 0), bit(tr, "uo", 1), bit(tr, "uo", 2)
        words, tm = i2s_receive(sck, ws, sd)
        want = [(c, 16, v) for l, r in frames for c, v in (("L", l), ("R", r))]
        assert words[:12] == want, f"I2S words {[(c, n, hex(v)) for c, n, v in words]}"
        assert all(w == (("L", "R")[i % 2], 16, 0) for i, w in enumerate(words[12:])), f"silence {words[12:]}"
        fs = 50e6 / (tm["T"] * 32)
        dut._log.info(f"PASS test_census_i2s: {len(words)} words, SCK {tm}, fs {fs:.2f} Hz")
    finally:
        h.close()
