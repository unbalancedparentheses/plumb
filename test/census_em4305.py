"""Census: EM4205/EM4305 RFID reader downlink (`em4305_reader.pasm`) against an independent
tag-side demodulator of the 125 kHz field."""
from __future__ import annotations

from typing import Dict, List

import cocotb

from census_common import bit, boot, edges, push_schedule, run

FC = 400  # one field clock, 125 kHz
BIT = 32 * FC
FFS = 60 * FC


def frame_login(password: int) -> List[int]:
    return _frame([0, 0, 1], [], password)


def frame_write(addr: int, data: int) -> List[int]:
    a = [(addr >> k) & 1 for k in range(4)] + [0, 0]
    return _frame([0, 1, 0], a + [sum(a) & 1], data)


def _frame(cmd: List[int], extra: List[int], word: int) -> List[int]:
    """Logic 0, command (3 bits) + even parity, extra fields, 4 rows of 8 data bits (least
    significant byte first, each MSB first) + even row parity, 8 column parity bits, stop 0."""
    rows = [(word >> (8 * k)) & 0xFF for k in range(4)]
    out = [0] + cmd + [sum(cmd) & 1] + extra
    for r in rows:
        b = [(r >> (7 - i)) & 1 for i in range(8)]
        out += b + [sum(b) & 1]
    col = rows[0] ^ rows[1] ^ rows[2] ^ rows[3]
    return out + [(col >> (7 - i)) & 1 for i in range(8)] + [0]


def to_bytes(bits: List[int]) -> List[int]:
    bits = bits + [1] * (-len(bits) % 8)  # pad with 1s: unmodulated field
    return [len(bits) // 8] + [sum(bits[8 * k + i] << (7 - i) for i in range(8)) for k in range(len(bits) // 8)]


def tag_receive(wave: List[int]) -> List[Dict]:
    """Independent tag-side demodulator. The field is a carrier: every edge must be on the 200
    cycle grid of the first one. A first field stop is >= 40 FC with no edge; then 32-FC bit
    slots from the first rise after it: a slot whose edges are exactly 16 FC of carrier then
    nothing is a 0, a slot of 32 FC of carrier is a 1; anything else is an error. The command
    (first 5 bits) gives the frame length; parities and the stop bit are checked."""
    e = edges(wave)
    assert all((x - e[0]) % 200 == 0 for x in e), "carrier edge off the 200-cycle grid"
    es = set(e)
    frames = []
    for i in range(1, len(e)):
        if e[i] - e[i - 1] < 40 * FC:
            continue
        gap = e[i] - e[i - 1]
        t0 = e[i]
        bits: List[int] = []

        def slot(k):
            s = t0 + k * BIT
            got = sorted(x for x in es if s <= x < s + BIT)
            if got == list(range(s, s + BIT, 200)):
                return 1
            assert got == list(range(s, s + 16 * FC, 200)), f"bad bit slot at {s}"
            return 0
        bits = [slot(k) for k in range(5)]
        assert bits[0] == 0 and sum(bits[1:4]) % 2 == bits[4], f"command {bits}"
        cmd = bits[1] * 4 + bits[2] * 2 + bits[3]
        n = {1: 50, 2: 57}[cmd]
        bits += [slot(k) for k in range(5, n)]
        p = 5
        f = {"ffs": gap, "cmd": cmd}
        if cmd == 2:
            a = bits[5:11]
            assert sum(a) % 2 == bits[11] and a[4:] == [0, 0], f"address {bits[5:12]}"
            f["addr"] = sum(a[k] << k for k in range(4))
            p = 12
        rows = []
        for r in range(4):
            b = bits[p + 9 * r:p + 9 * r + 8]
            assert sum(b) % 2 == bits[p + 9 * r + 8], f"row {r} parity"
            rows.append(sum(x << (7 - i) for i, x in enumerate(b)))
        col = sum(x << (7 - i) for i, x in enumerate(bits[p + 36:p + 44]))
        assert col == rows[0] ^ rows[1] ^ rows[2] ^ rows[3], "column parity"
        assert bits[p + 44] == 0 and len(bits) == p + 45, "stop bit"
        f["word"] = sum(r << (8 * k) for k, r in enumerate(rows))
        frames.append(f)
    return frames


@cocotb.test()
async def test_census_em4305(dut):
    """Login (password 0x12345678) then Write Word (address 1, 0xCAFE5A01), each after 300 FC of
    plain field. Checks the carrier grid, the 60-FC first field stop, every bit slot exactly,
    the frame fields and parities."""
    f1, f2 = to_bytes(frame_login(0x12345678)), to_bytes(frame_write(1, 0xCAFE5A01))
    s1 = 130_000
    s2 = s1 + FFS + 8 * (len(f1) - 1) * BIT + 350 * FC
    pushes: Dict[int, int] = {}
    for s, fr in ((s1, f1), (s2, f2)):
        for k, b in enumerate(fr):
            at = s + 100 * k if k < 4 else s + FFS + (k - 3) * 8 * BIT
            pushes.update(push_schedule(0, [b], at, 64))
    total = s2 + FFS + 8 * (len(f2) - 1) * BIT + 350 * FC
    h = await boot(dut, {0: "em4305_reader"}, stream=True)
    try:
        tr = await run(h, total, pushes=pushes)
        fr = tag_receive(bit(tr, "uo", 0))
        assert [(f["cmd"], f.get("addr"), f["word"]) for f in fr] == [(1, None, 0x12345678), (2, 1, 0xCAFE5A01)], fr
        assert all(f["ffs"] == FFS + 200 for f in fr), fr
        dut._log.info(f"PASS test_census_em4305: {fr}")
    finally:
        h.close()
