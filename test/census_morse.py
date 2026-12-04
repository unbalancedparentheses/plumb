"""Census: Morse keyer (`morse_tx.pasm`) against an independent ITU-R M.1677-1 decoder."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import asm1, bit, boot, run, runs

ITU = {".-": "A", "-...": "B", "-.-.": "C", "---": "O", "...": "S", ".--.": "P", ".-..": "L",
       "..-": "U", "--": "M", ".": "E", "-": "T"}
UNIT = 50_000  # the test runs the keyer at 1 ms per unit (words 23 and 31 patched to U = 1)


def morse_decode(key: List[int]) -> dict:
    """ITU-R M.1677-1: dash = 3 dots, element space 1, letter space 3, word space 7. The unit is
    the shortest key-down; every mark and space must be within 1 % of 1, 3 or 7 units."""
    rr = [(lvl, n) for lvl, _, n in runs(key)]
    k = next(i for i, (lvl, _) in enumerate(rr) if lvl == 1)
    body = rr[k:]
    unit = min(n for lvl, n in body if lvl == 1)
    text, sym = "", ""
    for i, (lvl, n) in enumerate(body):
        u = n / unit
        if lvl == 1:
            assert abs(u - 1) < 0.01 or abs(u - 3) < 0.01, f"mark of {u:.4f} units"
            sym += "." if u < 2 else "-"
        else:
            last = i == len(body) - 1
            if not last:
                assert min(abs(u - x) for x in (1, 3, 7)) < 0.01, f"space of {u:.4f} units"
            if u > 2 or last:
                text += ITU[sym]
                sym = ""
                if u > 5 or last:
                    text += " "
    return {"unit_cycles": unit, "text": text.strip(), "marks": sorted({n for lvl, n in body if lvl}),
            "spaces": sorted({n for lvl, n in body[:-1] if not lvl})}


@cocotb.test()
async def test_census_morse(dut):
    """Keys "SOS" (then a word space) at 1 ms per unit: words 23 and 31 patched from U = 60
    (20 WPM) to U = 1 to keep the simulation short; the timing loop is the same. Checks the
    text and that every mark and space is 1, 3 or 7 units within 1 %."""
    codes = "01010111" "10101011" "01010100"  # S, O, S + end of word
    data = [int(codes[i:i + 8], 2) for i in range(0, 24, 8)]
    patch = {0: {23: asm1("LDI r3, 1"), 31: asm1("LDI r3, 1")}}
    h = await boot(dut, {0: "morse_tx"}, host={0: data}, patch=patch)
    try:
        tr = await run(h, 34 * UNIT + 20_000)
        rx = morse_decode(bit(tr, "uo", 0))
        assert rx["text"] == "SOS", f"Morse decoded {rx['text']!r}"
        assert abs(rx["unit_cycles"] - UNIT) <= 10, f"unit {rx['unit_cycles']} cycles"
        dut._log.info(f"PASS test_census_morse: {rx}")
    finally:
        h.close()
