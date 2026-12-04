"""Census: PT2262-style remote-control encoder (`rc_encode_tx.pasm`) against an independent
decoder written from the PT2262 datasheet."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import CYCLE_NS, bit, boot, run, runs

ALPHA = 2510  # oscillator period chosen for the program, cycles (50.2 us)


def pt2262_receive(dout: List[int]) -> dict:
    """Independent PT2262 decoder: a pulse is a high then a low of 16 alpha together, short
    (4 alpha high, 12 low) or long (12 high, 4 low); two pulses make a bit: short short = 0,
    long long = 1, short long = f. The word is 12 bits then the sync (4 alpha high, >= 124 low).
    alpha is measured from the first pulse period (16 alpha)."""
    rr = [(lvl, n) for lvl, _, n in runs(dout)]
    k = next(i for i, (lvl, _) in enumerate(rr) if lvl == 1)
    alpha = (rr[k][1] + rr[k + 1][1]) / 16
    pulses = []
    for j in range(24):
        hi, lo = rr[k + 2 * j][1], rr[k + 2 * j + 1][1]
        assert hi + lo == 16 * alpha, f"pulse {j}: {hi}+{lo} cycles is not 16 alpha"
        if (hi, lo) == (4 * alpha, 12 * alpha):
            pulses.append("s")
        elif (hi, lo) == (12 * alpha, 4 * alpha):
            pulses.append("l")
        else:
            raise AssertionError(f"pulse {j}: high {hi}, low {lo} cycles is neither short nor long")
    trits = []
    for j in range(12):
        pair = pulses[2 * j] + pulses[2 * j + 1]
        assert pair in ("ss", "ll", "sl"), f"bit {j}: pulse pair {pair} is not 0, 1 or f"
        trits.append({"ss": "0", "ll": "1", "sl": "f"}[pair])
    sh, sl = rr[k + 48][1], rr[k + 49][1]
    assert sh == 4 * alpha and sl >= 124 * alpha, f"sync high {sh}, low {sl} cycles"
    return {"alpha_us": alpha * CYCLE_NS / 1000, "trits": "".join(trits), "sync_low_alpha": sl / alpha}


@cocotb.test()
async def test_census_rc_encode(dut):
    """PT2262 code word 01f0ff1001f1 (0, 1 and float bits) and its sync bit. Checks every pulse
    is exactly 4/12 or 12/4 alpha, the tri-state bits, and the sync (4 alpha high, >= 124 low)."""
    word = "01f0ff1001f1"
    flags = "".join({"0": "00", "1": "11", "f": "01"}[c] for c in word)
    data = [int(flags[i:i + 8], 2) for i in range(0, 24, 8)]
    h = await boot(dut, {0: "rc_encode_tx"}, host={0: data})
    try:
        tr = await run(h, 512 * ALPHA + 20_000)
        rx = pt2262_receive(bit(tr, "uo", 0))
        assert rx["trits"] == word, f"PT2262 word {rx['trits']}, expected {word}"
        assert rx["alpha_us"] == ALPHA * CYCLE_NS / 1000
        dut._log.info(f"PASS test_census_rc_encode: {rx}")
    finally:
        h.close()
