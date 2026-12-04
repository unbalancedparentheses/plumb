"""Census: Qi (WPC) power-receiver packets (`qi_rx_packet.pasm`) against an independent Qi
power-transmitter demodulator."""
from __future__ import annotations

from functools import reduce
from typing import List

import cocotb

from census_common import bit, boot, edges, push_schedule, run

BIT = 25000  # 500 us, 2 kbit/s


def qi_packet(header: int, msg: List[int]) -> List[int]:
    return [header] + msg + [reduce(lambda a, b: a ^ b, msg, header)]


def qi_receive(wave: List[int]) -> List[dict]:
    """Independent demodulator for WPC differential bi-phase: a transition every bit time, and
    one more in the middle for a 1. Bit lengths must be 500 us +/- 4 % (WPC); intervals are
    classified as full (0) or two halves (1). A packet is >= 11 preamble 1s, then 11-bit byte
    frames (start 0, 8 data LSB first, odd parity, stop 1) until the line is quiet for more than
    a bit; the header gives the message length; the last byte is the XOR checksum."""
    e = edges(wave)
    bits: List[List[int]] = [[]]
    lens: List[int] = []
    i = 0
    while i + 1 < len(e):
        d = e[i + 1] - e[i]
        if abs(d - BIT) <= 0.04 * BIT:
            bits[-1].append(0)
            lens.append(d)
            i += 1
        elif abs(d - BIT / 2) <= 0.02 * BIT and i + 2 < len(e) and abs(e[i + 2] - e[i] - BIT) <= 0.04 * BIT:
            bits[-1].append(1)
            lens.append(e[i + 2] - e[i])
            i += 2
        else:
            assert d > 1.25 * BIT, f"bad interval {d} cycles at {e[i]}"
            bits.append([])
            i += 1
    packets = []
    for b in bits:
        if not b:
            continue
        pre = b.index(0)
        assert pre >= 11 and all(b[:pre]), f"preamble {b[:pre + 1]}"
        frames = b[pre:]
        out = []
        while len(frames) >= 11:
            f, frames = frames[:11], frames[11:]
            assert f[0] == 0 and f[10] == 1, f"start/stop {f}"
            v = sum(x << k for k, x in enumerate(f[1:9]))
            assert (sum(f[1:10]) % 2) == 1, f"parity error on 0x{v:02x}"
            out.append(v)
        assert not frames, f"{len(frames)} stray bits"
        h = out[0]
        n = 1 + h // 32 if h < 0x20 else 2 + (h - 32) // 16 if h < 0x80 else 8 + (h - 128) // 8 if h < 0xE0 else 20 + (h - 224) // 4
        assert len(out) == n + 2, f"packet length {len(out)} for header 0x{h:02x}"
        assert reduce(lambda a, c: a ^ c, out[:-1]) == out[-1], "checksum error"
        packets.append({"preamble": pre, "bytes": out})
    return packets, (min(lens), max(lens))


@cocotb.test()
async def test_census_qi(dut):
    """Two Qi packets at 2 kbit/s: Signal Strength (0x01, 0x80) and Control Error (0x03, -5).
    Checks preamble, framing, odd parity (computed by the firmware), checksum, bit timing."""
    p1, p2 = qi_packet(0x01, [0x80]), qi_packet(0x03, [0xFB])
    h = await boot(dut, {0: "qi_rx_packet"}, host={0: p1}, stream=True)
    try:
        t1 = (12 + 33) * BIT
        tr = await run(h, 2 * t1 + 3 * BIT + 4 * BIT, pushes=push_schedule(0, p2, t1 + 2 * BIT, 100))
        pk, (lo, hi) = qi_receive(bit(tr, "uo", 0))
        assert [p["bytes"] for p in pk] == [p1, p2], f"Qi packets {pk}"
        assert all(p["preamble"] == 12 for p in pk)
        assert lo >= BIT - 10 and hi <= BIT + 10, f"bit lengths {lo}..{hi} cycles"
        dut._log.info(f"PASS test_census_qi: {pk}, bit lengths {lo}..{hi} cycles")
    finally:
        h.close()
