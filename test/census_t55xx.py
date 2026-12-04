"""Census: ATA5577/T55xx downlink (`t55xx_writer.pasm`) against an independent tag demodulator."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import bit, boot, push_schedule, run, runs

TC = 400  # cycles per carrier period: 125 kHz at 50 MHz


def t5577_demodulate(coil: List[int]) -> dict:
    """Independent ATA5577 downlink receiver (datasheet, fixed-bit-length encoding). The field is
    off while the coil signal has no edge for more than one carrier period. A first gap of
    10..50 Tc is the start gap; every later gap (8..30 Tc) ends a bit whose field-on time is a 0
    for 16..32 Tc and a 1 for 48..64 Tc."""
    rr = runs(coil)
    halves = [n for (lvl, s, n) in rr[1:-1] if n <= TC]
    gaps = [(s, n) for (lvl, s, n) in rr if lvl == 0 and n > TC]
    assert gaps, "no field gap"
    bits, ons, gap_tc = [], [], []
    for (s0, n0), (s1, n1) in zip(gaps, gaps[1:]):
        on = (s1 - (s0 + n0)) / TC  # field on between two gaps
        ons.append(on)
        gap_tc.append(n1 / TC)
        if 16 <= on <= 32:
            bits.append(0)
        elif 48 <= on <= 64:
            bits.append(1)
        else:
            raise AssertionError(f"field-on time {on} Tc is neither a 0 nor a 1")
    return {"start_gap_tc": gaps[0][1] / TC, "gaps_tc": gap_tc, "bits": bits, "ons": ons,
            "halves": sorted(set(halves))}


@cocotb.test()
async def test_census_t55xx(dut):
    """T5577 standard write to block 1 (opcode 10, lock 0, data 0x00148040, address 1): 38 bits.
    Checks the 125 kHz carrier (200-cycle halves), start gap 10..50 Tc, write gaps 8..30 Tc,
    0/1 field-on windows, and the decoded command."""
    data, addr = 0x00148040, 1
    cmd = [1, 0, 0] + [(data >> k) & 1 for k in range(31, -1, -1)] + [(addr >> k) & 1 for k in range(2, -1, -1)]
    pad = cmd + [0] * (-len(cmd) % 8)
    q = [len(cmd)] + [sum(pad[i + k] << (7 - k) for k in range(8)) for i in range(0, len(pad), 8)]
    h = await boot(dut, {0: "t55xx_writer"}, host={0: q[:4]}, stream=True)
    try:
        tr = await run(h, 880_000, pushes=push_schedule(0, q[4:], 100_000, 400_000))
        d = t5577_demodulate(bit(tr, "uo", 0))
        assert d["bits"] == cmd, f"tag decoded {d['bits']}"
        assert 10 <= d["start_gap_tc"] <= 50, f"start gap {d['start_gap_tc']} Tc"
        assert all(8 <= g <= 30 for g in d["gaps_tc"]), f"write gaps {sorted(set(d['gaps_tc']))} Tc"
        assert d["halves"] == [200], f"carrier half periods {d['halves']} cycles"
        dut._log.info(f"PASS test_census_t55xx: write block {addr} = 0x{data:08x}, start gap {d['start_gap_tc']} Tc, "
                      f"write gaps {sorted(set(d['gaps_tc']))} Tc, on-times {sorted(set(d['ons']))} Tc")
    finally:
        h.close()
