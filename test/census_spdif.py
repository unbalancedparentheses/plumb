"""Census: S/PDIF transmitter (`spdif_tx.pasm`) against an independent IEC 60958 receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import bit, boot, push_schedule, run, runs

UI = 12  # cycles per unit interval (half a time slot)
PRE = {0x17: "B", 0x1D: "M", 0x1B: "W"}
PRE_LEVELS = {"B": "11101000", "M": "11100010", "W": "11100100"}  # after a 0; inverted after a 1


def spdif_receive(line: List[int]) -> dict:
    """Independent IEC 60958 receiver: the unit interval is the shortest run; the line is sampled
    once per UI from the first transition. Each subframe is a preamble (8 UIs, B, M or W in
    either polarity, the only place a run is 3 UIs) and 28 biphase-mark slots: a transition at
    the start of every slot, one in the middle for a 1. Checks that every run is 1, 2 or 3 UIs,
    the slot transitions, and even parity over slots 4..31. Returns the subframes."""
    rr = runs(line)
    k0 = next(i for i, (lvl, _, _) in enumerate(rr) if lvl == 0)
    body = rr[k0:-1]
    ui = min(n for _, _, n in body)
    assert all(n in (ui, 2 * ui, 3 * ui) for _, _, n in body), f"S/PDIF runs {sorted(set(n for _, _, n in body))}"
    t0 = body[0][1]
    u = [line[t0 + i * ui + ui // 2] for i in range((len(line) - t0) // ui)]
    subs = []
    pos = 0
    while pos + 64 <= len(u):
        prev = line[t0 - 1] if pos == 0 else u[pos - 1]
        if all(x == prev for x in u[pos:pos + 8]):
            break  # idle: the stream ended
        pre = "".join(str(x ^ prev) for x in u[pos:pos + 8])
        name = next((n for n, p in PRE_LEVELS.items() if p == pre), None)
        assert name, f"no preamble at UI {pos}: {pre}"
        bits = []
        for s in range(28):
            a, b = u[pos + 8 + 2 * s], u[pos + 9 + 2 * s]
            assert a != u[pos + 7 + 2 * s], f"subframe {len(subs)} slot {s + 4}: no transition at its start"
            bits.append(int(a != b))
        assert sum(bits) % 2 == 0, f"subframe {len(subs)}: parity"
        subs.append({"pre": name, "aux_audio": sum(b << i for i, b in enumerate(bits[:24])),
                     "v": bits[24], "u": bits[25], "c": bits[26]})
        pos += 64
    return {"ui_ns": ui * 20, "subframes": subs}


@cocotb.test()
async def test_census_spdif(dut):
    """S/PDIF: 6 frames (12 subframes: B or M then W) of 16-bit stereo samples, streamed. The
    receiver checks the preambles, biphase-mark coding, even parity, V = U = C = 0 and the
    audio words, and the frame rate: 1,536 cycles = 30.72 us per frame (32.552 kHz)."""
    samples = [(0x1234 + 0x111 * i, (0xABCD - 0x0F0F * i) & 0xFFFF) for i in range(6)]
    data: List[int] = []
    pres = []
    for i, (l, r) in enumerate(samples):
        for pat, s in ((0x17 if i == 0 else 0x1D, l), (0x1B, r)):
            data += [pat, 0x00, s & 0xFF, s >> 8]
            pres.append(PRE[pat])
    # when each byte is taken: subframe n starts at 8 + 768 n; preamble, audio bytes 0, 1, 2
    take = [4 if k == 0 else 8 + 768 * (k // 4) + (-11, 85, 283, 475)[k % 4] for k in range(len(data))]
    h = await boot(dut, {0: "spdif_tx"}, host={0: data[:4]}, stream=True)
    try:
        pushes = {}
        for k in range(4, len(data)):
            pushes.update(push_schedule(0, [data[k]], take[k - 4] + 20, 64))
        tr = await run(h, 8 + 768 * 12 + 500, pushes=pushes)
        rx = spdif_receive(bit(tr, "uo", 0))
        subs = rx["subframes"]
        assert rx["ui_ns"] == 240, f"UI {rx['ui_ns']} ns"
        assert [s["pre"] for s in subs] == pres, f"preambles {[s['pre'] for s in subs]}"
        got = [s["aux_audio"] >> 8 for s in subs]
        assert got == [x for lr in samples for x in lr], f"audio {[hex(g) for g in got]}"
        assert all(s["aux_audio"] & 0xFF == 0 and (s["v"], s["u"], s["c"]) == (0, 0, 0) for s in subs)
        dut._log.info(f"PASS test_census_spdif: {len(subs)} subframes, UI 240 ns, fs {50e6 / 1536:.1f} Hz")
    finally:
        h.close()
