"""Census: EM4100 RFID tag emulator (`em4100_tag.pasm`) clocked by a modelled reader field."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import bit, boot, push_schedule, run, runs

RF = 400  # cycles per period of the 125 kHz field at 50 MHz
HALF = 32 * RF  # half bit, RF/64


def em4100_frame(customer: int, ident: int) -> List[int]:
    """The 64-bit EM4100 frame from the datasheet: 9 ones, 10 rows of 4 data bits (customer ID
    then 32-bit ID, MSB first) each with even parity, 4 even column parities, stop bit 0."""
    nib = [(customer >> 4) & 0xF, customer & 0xF] + [(ident >> (28 - 4 * i)) & 0xF for i in range(8)]
    bits = [1] * 9
    for n in nib:
        row = [(n >> (3 - k)) & 1 for k in range(4)]
        bits += row + [sum(row) % 2]
    for c in range(4):
        bits.append(sum((n >> (3 - c)) & 1 for n in nib) % 2)
    return bits + [0]


def em4100_read(mod: List[int]) -> dict:
    """Independent reader: rebuild half-bit slots from the modulation runs (each must be 1 or 2
    half bits of 32 field periods, to within 8 cycles), Manchester-decode (loaded first half =
    1) at the phase where every bit has its mid-bit transition, find the header (a 0, then nine
    1s; the format allows nine 1s nowhere else), then check the row parities, the column
    parities and the stop bit of the 64-bit frame that follows."""
    rr = runs(mod)
    k = next(i for i, (lvl, _, _) in enumerate(rr) if lvl == 1)
    slots: List[int] = []
    for lvl, s, n in rr[k:-1]:
        m = round(n / HALF)
        assert m in (1, 2) and abs(n - m * HALF) <= 8, f"modulation run of {n} cycles at {s}"
        slots += [lvl] * m
    slots.append(0)  # the final unloaded half merges with the idle line
    for lead in ([], [0]):  # the first edge is a bit start or (after an unloaded half) a mid-bit
        sl = lead + slots
        sl = sl[:len(sl) // 2 * 2]
        if all(sl[i] != sl[i + 1] for i in range(0, len(sl), 2)):
            break
    else:
        raise AssertionError("no Manchester phase with a transition in every bit")
    bits = [sl[i] for i in range(0, len(sl), 2)]
    h = next(i + 1 for i in range(len(bits) - 9) if bits[i] == 0 and bits[i + 1:i + 10] == [1] * 9)
    bits = bits[h:h + 64]
    assert len(bits) == 64, f"{len(bits)} bits after the header"
    assert bits[:9] == [1] * 9 and bits[63] == 0
    rows = [bits[9 + 5 * r: 14 + 5 * r] for r in range(10)]
    assert all(sum(r) % 2 == 0 for r in rows), "row parity"
    cols = bits[59:63]
    assert all((sum(r[c] for r in rows) + cols[c]) % 2 == 0 for c in range(4)), "column parity"
    nib = [int("".join(map(str, r[:4])), 2) for r in rows]
    return {"customer": nib[0] * 16 + nib[1], "id": int("".join(f"{n:x}" for n in nib[2:]), 16)}


@cocotb.test()
async def test_census_em4100(dut):
    """EM4100 tag, customer 0x12, ID 0x34ABCD56: the reader's 125 kHz field clocks the tag
    (ui_in[0]). As a tag sends its frame over and over, the last 8 bits of a frame go first, then
    the whole frame. The frame is read back from the modulation with header, row and column
    parity and stop bit checked, every half bit 32 field periods."""
    frame = em4100_frame(0x12, 0x34ABCD56)
    bits = frame[56:] + frame
    data = [int("".join(map(str, bits[i:i + 8])), 2) for i in range(0, 72, 8)]
    h = await boot(dut, {0: "em4100_tag"}, host={0: data[:4]}, stream=True)
    try:
        pushes = {}
        for k, b in enumerate(data[4:]):
            pushes.update(push_schedule(0, [b], 100_000 + k * 16 * HALF, 64))
        tr = await run(h, 72 * 2 * HALF + 20_000, pushes=pushes,
                       peer=lambda t, uo, uio, oe: (((t + 1) // (RF // 2)) % 2, 0))
        rx = em4100_read(bit(tr, "uo", 0))
        assert rx == {"customer": 0x12, "id": 0x34ABCD56}, f"EM4100 read {rx}"
        dut._log.info(f"PASS test_census_em4100: customer 0x{rx['customer']:02x}, ID 0x{rx['id']:08x}")
    finally:
        h.close()
