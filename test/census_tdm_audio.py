"""Census: TDM4 audio transmitter (`tdm_tx.pasm`) against an independent TDM receiver."""
from __future__ import annotations

from typing import List, Tuple

import cocotb

from census_common import bit, boot, edges, push_schedule, run

CELL = 16  # cycles per BCLK period
SLOTS, BITS = 4, 16


def tdm_receive(bclk: List[int], fs: List[int], sd: List[int]) -> Tuple[List[List[int]], dict]:
    """Independent TDM receiver, DSP mode A (1-bit delay): FSYNC and data are sampled on BCLK
    rising edges; FSYNC high at a rising edge means the next bit is the MSB of slot 0. Collects
    SLOTS x BITS bits per frame. Checks BCLK is periodic with >= 40 % high and low, FSYNC is high
    for exactly one bit per frame, frames are back to back, and FSYNC/data never change within
    40 ns (2 cycles) of a rising edge (setup/hold of typical TDM codecs is <= 10 ns)."""
    rises = [t for t in edges(bclk) if bclk[t] == 1]
    falls = [t for t in edges(bclk) if bclk[t] == 0]
    periods = {b - a for a, b in zip(rises, rises[1:])}
    assert len(periods) == 1, f"BCLK periods {periods}"
    T = periods.pop()
    high = min(f - r for r in rises for f in falls if 0 < f - r <= T)
    assert high >= 0.4 * T and T - high >= 0.4 * T, f"BCLK high {high} of {T}"
    for w in (fs, sd):
        for e in edges(w, rises[0]):
            assert all(abs(e - r) > 2 for r in rises), f"FSYNC/data edge at {e} within 2 cycles of a BCLK edge"
    syncs = [k for k, t in enumerate(rises) if fs[t]]
    assert all(b - a == SLOTS * BITS for a, b in zip(syncs, syncs[1:])), f"FSYNC spacing {syncs}"
    frames = []
    for k in syncs:
        bits = [sd[t] for t in rises[k + 1:k + 1 + SLOTS * BITS]]
        if len(bits) < SLOTS * BITS:
            break
        frames.append([sum(b << (BITS - 1 - i) for i, b in enumerate(bits[s * BITS:(s + 1) * BITS])) for s in range(SLOTS)])
    return frames, {"T": T, "high": high}


@cocotb.test()
async def test_census_tdm_audio(dut):
    """TDM4, 16-bit slots at 48.83 kHz: four frames streamed by the host, then silence. Checks
    every slot value, the one-bit frame sync with one-bit delay, and the clock and data timing."""
    frames = [[0x1234, 0x5678, 0x9ABC, 0xDEF0], [0x8000, 0x0001, 0xFFFF, 0x0000],
              [0xA5A5, 0x5A5A, 0x00FF, 0xFF00], [0x1111, 0x2222, 0x4444, 0x8888]]
    data = [b for f in frames for w in f for b in (w >> 8, w & 0xFF)]
    h = await boot(dut, {0: "tdm_tx"}, host={0: data[:4]}, stream=True)
    try:
        tr = await run(h, CELL * 64 * 6 + 100, pushes=push_schedule(0, data[4:], 200, 8 * CELL))
        got, tm = tdm_receive(bit(tr, "uo", 0), bit(tr, "uo", 1), bit(tr, "uo", 2))
        assert got[:4] == frames, f"TDM frames {[[hex(v) for v in f] for f in got]}"
        assert all(f == [0] * SLOTS for f in got[4:]) and len(got) >= 5, f"silence {got[4:]}"
        dut._log.info(f"PASS test_census_tdm_audio: {len(got)} frames, BCLK {tm}, fs {50e6 / (tm['T'] * 64):.1f} Hz")
    finally:
        h.close()
