"""Census: Oregon Scientific v3 weather-sensor OOK transmitter (`oregon_v3_tx.pasm`) against an
independent Oregon v3 receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import bit, boot, edges, push_schedule, run

HALF = 24414  # 488.28 us: half of a 1024 bit/s Manchester cell
CELL = 2 * HALF

# THWR800 (sensor ID C844, temperature only), channel 1, rolling code 0x5B, battery OK, +21.7 C
NIBBLES = [0xC, 0x8, 0x4, 0x4, 0x1, 0x5, 0xB, 0x0, 0x7, 0x1, 0x2, 0x0]


def oregon_v3_bits(nibbles: List[int]) -> List[int]:
    """Air bits: 24 preamble 1s, sync 0xA, nibbles LSB first, the v3 checksum (sum of the
    nibbles, low nibble first) and one 0 nibble of padding to a whole byte."""
    cs = sum(nibbles) & 0xFF
    body = nibbles + [cs & 0xF, cs >> 4, 0]
    return [1] * 24 + [0, 1, 0, 1] + [(n >> i) & 1 for n in body for i in range(4)]


def oregon_receive(wave: List[int]) -> dict:
    """Independent receiver: locks on the first carrier-on edge, requires every edge on the
    half-cell grid, decodes each cell as its first half (Manchester, first half = the bit) and
    checks the second half is the complement. Then: a preamble of 1s, the sync 0101, nibbles LSB
    first, and the v3 checksum over nibbles 0..11."""
    t0 = wave.index(1)
    for e in edges(wave, t0):
        assert (e - t0) % HALF == 0, f"edge at {e} off the {HALF}-cycle half-bit grid"
    bits = []
    t = t0
    while t + CELL <= len(wave) and (wave[t + HALF // 2] or wave[t + HALF + HALF // 2]):
        a, b = wave[t + HALF // 2], wave[t + HALF + HALF // 2]
        assert a != b, f"no mid-cell transition at {t}"
        bits.append(a)
        t += CELL
    pre = bits.index(0)
    assert bits[pre:pre + 4] == [0, 1, 0, 1], f"sync {bits[pre:pre + 4]}"
    data = bits[pre + 4:]
    nib = [sum(data[4 * i + k] << k for k in range(4)) for i in range(len(data) // 4)]
    cs = sum(nib[:12]) & 0xFF
    return {"preamble": pre, "nibbles": nib, "checksum_ok": nib[12] + 16 * nib[13] == cs,
            "temp": (nib[10] * 10 + nib[9] + nib[8] / 10) * (-1 if nib[11] else 1)}


@cocotb.test()
async def test_census_oregon(dut):
    """Oregon v3 THWR800 message (+21.7 C, channel 1), 88 bits at 1024 bit/s (86 ms), bytes
    streamed. Checks the half-bit grid, preamble, sync, nibbles and checksum."""
    bits = oregon_v3_bits(NIBBLES)
    data = [sum(bits[8 * k + i] << i for i in range(8)) for k in range(len(bits) // 8)]
    h = await boot(dut, {0: "oregon_v3_tx"}, host={0: data[:4]}, stream=True)
    try:
        tr = await run(h, len(bits) * CELL + 6 * CELL,
                       pushes=push_schedule(0, data[4:], 300_000, 8 * CELL))
        r = oregon_receive(bit(tr, "uo", 0))
        assert r["preamble"] == 24 and r["nibbles"][:12] == NIBBLES and r["checksum_ok"], f"Oregon {r}"
        assert abs(r["temp"] - 21.7) < 1e-9
        dut._log.info(f"PASS test_census_oregon: {r}, {50e6 / CELL:.2f} bit/s")
    finally:
        h.close()
