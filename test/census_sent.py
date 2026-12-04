"""Census: SENT (SAE J2716) transmitter (`sent_tx.pasm`) against an independent SENT receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import bit, boot, edges, push_schedule, run

TICK = 150  # 3 us


def crc4_table() -> List[int]:
    """Remainders of (i << 4) by x^4 + x^3 + x^2 + 1, the J2716 CRC-4 table."""
    out = []
    for i in range(16):
        r = i << 4
        for b in range(7, 3, -1):
            if r & (1 << b):
                r ^= 0x1D << (b - 4)
        out.append(r)
    return out


CRC4 = crc4_table()
assert CRC4 == [0, 13, 7, 10, 14, 3, 9, 4, 1, 12, 6, 11, 15, 2, 8, 5]  # the table in SAE J2716


def sent_crc(data: List[int]) -> int:
    """J2716 (2010) recommended CRC-4 over the data nibbles: seed 5, augmented by a zero nibble."""
    c = 5
    for n in data:
        c = CRC4[c] ^ n
    return CRC4[c]


def sent_bytes(status: int, data: List[int]) -> List[int]:
    n = [status] + data + [sent_crc(data)]
    return [(n[i] << 4) | n[i + 1] for i in range(0, 8, 2)]


def sent_receive(wave: List[int]) -> List[dict]:
    """Independent SENT receiver: pulses are measured falling edge to falling edge; a pulse of
    56 ticks within +/-20 % of the nominal 3 us tick is a sync pulse and calibrates the tick; the
    next 8 pulses are nibbles of 12..27 calibrated ticks (status, 6 data, CRC), each low >= 4
    ticks. Frames whose CRC fails are reported with crc_ok False. Other pulses are ignored."""
    falls = [t for t in edges(wave) if wave[t] == 0]
    rises = [t for t in edges(wave) if wave[t] == 1]
    frames = []
    k = 0
    while k + 9 < len(falls):
        p = falls[k + 1] - falls[k]
        tick = p / 56
        if not (0.8 * TICK <= tick <= 1.2 * TICK):
            k += 1
            continue
        nib, lows = [], []
        for j in range(8):
            a, b = falls[k + 1 + j], falls[k + 2 + j]
            ticks = (b - a) / tick
            v = round(ticks) - 12
            assert abs(ticks - round(ticks)) < 0.05 and 0 <= v <= 15, f"nibble pulse of {ticks:.2f} ticks"
            nib.append(v)
            r = min(x for x in rises if x > a)
            lows.append((r - a) / tick)
        assert min(lows) >= 4, f"low time {min(lows)} ticks (J2716: >= 4)"
        frames.append({"status": nib[0], "data": nib[1:7], "crc_ok": nib[7] == sent_crc(nib[1:7]),
                       "tick_us": tick / 50, "low_ticks": sorted(set(lows)), "pulse": k})
        k += 9
    return frames


@cocotb.test()
async def test_census_sent(dut):
    """SENT fast channel at a 3 us tick: three frames back to back (the second and third streamed
    while the first goes out), then filler pulses. Checks the sync pulse, every nibble, the
    CRC-4, the 3.00 us tick and the low time."""
    frames = [(0x0, [0x1, 0x2, 0x3, 0x4, 0x5, 0x6]), (0x3, [0xF, 0xF, 0xF, 0x0, 0x0, 0x0]),
              (0xC, [0xA, 0x5, 0xA, 0x5, 0x7, 0x8])]
    data = [b for s, d in frames for b in sent_bytes(s, d)]
    h = await boot(dut, {0: "sent_tx"}, host={0: data[:4]}, stream=True)
    try:
        # Queue frame k+1 after frame k has read its last byte (at the end of its 6th nibble pulse)
        # and before frame k ends, so the frames go back to back.
        pushes, t = {}, 8
        for k, (st, d) in enumerate(frames):
            ticks = [56] + [12 + n for n in [st] + d + [sent_crc(d)]]
            if k + 1 < len(frames):
                lo, hi = t + sum(ticks[:7]) * TICK, t + sum(ticks) * TICK
                pushes.update(push_schedule(0, data[4 * (k + 1):4 * (k + 2)], (lo + hi) // 2 - 200, 100))
            t += sum(ticks) * TICK
        tr = await run(h, t + 262 * TICK + 2000, pushes=pushes)
        got = sent_receive(bit(tr, "uo", 0))
        assert [(f["status"], f["data"]) for f in got] == frames, f"SENT frames {got}"
        assert all(f["crc_ok"] for f in got), "CRC-4 mismatch"
        assert all(f["tick_us"] == 3.0 for f in got), f"ticks {[f['tick_us'] for f in got]}"
        assert all(b["pulse"] == a["pulse"] + 9 for a, b in zip(got, got[1:])), "frames not back to back"
        dut._log.info(f"PASS test_census_sent: {[(f['status'], f['data']) for f in got]}, tick 3.00 us, low 5 ticks")
    finally:
        h.close()
