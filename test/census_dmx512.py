"""Census: DMX512-A transmitter (`dmx512_tx.pasm`) against an independent E1.11 receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import US, bit, boot, push_schedule, run, runs, uart_decode

DMX_BIT = 200  # 4 us at 50 MHz


def dmx_receive(wave: List[int]) -> List[dict]:
    """Independent DMX512 receiver (ANSI E1.11): a low of at least 88 us is a BREAK, the high
    that follows is the MARK AFTER BREAK, then 250 kbit/s slots with 8 data bits and 2 stop
    bits. Returns per packet the break and MAB lengths (us) and the slot values."""
    packets: List[dict] = []
    rr = runs(wave)
    for k, (lvl, s, n) in enumerate(rr):
        if lvl == 0 and n >= 88 * US and k + 1 < len(rr):
            mab = rr[k + 1]
            nxt = rr[k + 2][1] if k + 2 < len(rr) else len(wave)
            # the packet runs until the next break or the end
            stop = next((s2 for (l2, s2, n2) in rr[k + 1:] if l2 == 0 and n2 >= 88 * US), len(wave))
            frames = uart_decode(wave, DMX_BIT, stops=2, start=nxt, end=stop)
            packets.append({"break_us": n / US, "mab_us": mab[2] / US,
                            "slots": [f["value"] for f in frames], "t": [f["t"] for f in frames]})
    return packets


@cocotb.test()
async def test_census_dmx512(dut):
    """DMX512: two packets (START code 0 and 5 slots, then START code 0 and 2 slots), the slots
    streamed while the packet goes out. Checks BREAK >= 92 us, MAB >= 12 us, 4 us bits exactly
    on the grid, two stop bits, slots back to back, the values, and BREAK to BREAK >= 1204 us."""
    p1 = [0x00, 0x10, 0xFF, 0x80, 0x55, 0x01]
    p2 = [0x00, 0xAA, 0x0F]
    h = await boot(dut, {0: "dmx512_tx"}, host={0: p1[:4]}, stream=True)
    try:
        pushes = push_schedule(0, p1[4:], 3000, 9000)
        pushes.update(push_schedule(0, p2, 25000, 100))
        tr = await run(h, 101000, pushes=pushes)
        wave = bit(tr, "uo", 0)
        pk = dmx_receive(wave)
        assert [p["slots"] for p in pk] == [p1, p2], f"DMX packets {[p['slots'] for p in pk]}"
        b2b = (pk[1]["t"][0] - pk[0]["t"][0]) / US
        assert b2b >= 1204, f"BREAK to BREAK {b2b} us (E1.11 minimum 1204 us)"
        for p in pk:
            assert p["break_us"] >= 92 and p["mab_us"] >= 12, f"BREAK {p['break_us']} us, MAB {p['mab_us']} us"
            gaps = {b - a for a, b in zip(p["t"], p["t"][1:])}
            assert gaps == {11 * DMX_BIT}, f"slot spacing {gaps} cycles (11 bits = 2200)"
        dut._log.info(f"PASS test_census_dmx512: {[(p['break_us'], p['mab_us'], p['slots']) for p in pk]}")
    finally:
        h.close()
