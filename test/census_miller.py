"""Census: ISO/IEC 14443 type A modified Miller encoder (`miller_tx.pasm`) against an
independent card-side (PICC) decoder written from ISO/IEC 14443-2."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import CYCLE_NS, bit, boot, push_schedule, run, runs

FC = 13.56e6
BIT_NS = 128 / FC * 1e9  # 9439.5 ns


def picc_decode(field: List[int]) -> List[dict]:
    """Card-side decoder: pauses (field low) mark the sequences. The first pause of a frame is
    the SOF (a Z) and sets the bit grid; each later pause sits at the start (Z) or the middle
    (X) of a bit time; a bit time with no pause is Y. Logic 1 = X, logic 0 = Y or Z (Z only
    after a 0). The frame ends with a logic 0 followed by a Y (two bit times without an X).
    Pause length must be 28/fc..40.5/fc (ISO 14443-2, 106 kbit/s). Returns frames as bit lists
    with the measured pause lengths."""
    pauses = [(s, n) for lvl, s, n in runs(field) if lvl == 0]
    frames: List[dict] = []
    i = 0
    while i < len(pauses):
        t0 = pauses[i][0]
        seq = {0: "Z"}
        lens = [pauses[i][1]]
        j = i + 1
        while j < len(pauses):
            off = (pauses[j][0] - t0) * CYCLE_NS / BIT_NS
            k, frac = int(off + 0.25), off + 0.25 - int(off + 0.25)
            if k > max(seq) + 2:
                break  # two empty bit times: the frame ended
            assert abs(off - round(off * 2) / 2) < 0.02, f"pause at {off:.3f} bit times is off the half-bit grid"
            seq[k] = "Z" if frac < 0.5 else "X"
            lens.append(pauses[j][1])
            j += 1
        last = max(seq)
        n = last + (3 if seq[last] == "X" else 2)  # after a 1 the EOF logic 0 is a Y; then the final Y
        s = [seq.get(k, "Y") for k in range(n)]
        bits = []
        prev = 0
        for k, c in enumerate(s[1:-1], 1):
            b = 1 if c == "X" else 0
            if c == "Z":
                assert prev == 0, f"Z after a 1 at bit {k}"
            if c == "Y" and prev == 0:
                raise AssertionError(f"Y after a 0 at bit {k} (must be Z)")
            bits.append(b)
            prev = b
        assert bits[-1] == 0 and s[-1] == "Y", "frame does not end with logic 0 then Y"
        for p in lens:
            assert 28 / FC * 1e9 <= p * CYCLE_NS <= 40.5 / FC * 1e9, f"pause {p * CYCLE_NS} ns"
        frames.append({"bits": bits[:-1], "pause_ns": sorted(set(p * CYCLE_NS for p in lens))})
        i = j
    return frames


def with_parity(data: List[int]) -> List[int]:
    bits = []
    for b in data:
        d = [(b >> k) & 1 for k in range(8)]
        bits += d + [1 - sum(d) % 2]  # odd parity
    return bits


def pack(bits: List[int]) -> List[int]:
    return [sum(b << k for k, b in enumerate(bits[i:i + 8])) for i in range(0, len(bits), 8)]


@cocotb.test()
async def test_census_miller(dut):
    """REQA (short frame, 7 bits 0x26), then ANTICOLLISION 93 20 (standard frame, odd parity
    after each byte). The card-side decoder checks SOF, the X/Y/Z rules, EOF, the half-bit grid
    of 9.4395 us and the pause length (2.06..2.99 us)."""
    reqa = [(0x26 >> k) & 1 for k in range(7)]
    anticoll = with_parity([0x93, 0x20])
    h = await boot(dut, {0: "miller_tx"}, host={0: [len(reqa)] + pack(reqa)}, stream=True)
    try:
        pushes = push_schedule(0, [len(anticoll)] + pack(anticoll), 6000, 100)
        tr = await run(h, 6000 + 22 * 472 + 2000, pushes=pushes)
        fr = picc_decode(bit(tr, "uo", 0))
        assert [f["bits"] for f in fr] == [reqa, anticoll], f"PICC decoded {[f['bits'] for f in fr]}"
        dut._log.info(f"PASS test_census_miller: REQA and 93 20, pauses {fr[0]['pause_ns']} ns, bit 9440 ns")
    finally:
        h.close()
