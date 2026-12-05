"""Census: Philips RC-6 mode 0 transmitter (`ir_rc6_tx.pasm`) against an independent receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import CYCLE_NS, US, bit, boot, run, runs

RC6_T_US = 444.44  # 16 periods of the 36 kHz carrier


def rc6_receive(env: List[int]) -> dict:
    """Independent RC-6 mode 0 receiver on the active-low envelope (mark = 0), from the RC-6
    format: leader mark 6 t and space 2 t, then Manchester cells where a 1 is mark-then-space:
    start bit (1), 3 mode bits, the toggle bit at double width (2 t halves), then 16 data bits.
    Rebuilds the sequence of t slots from the runs (each run must be a whole number of t) and
    reads the cells from it."""
    rr = runs(env)
    k = next(i for i, (lvl, _, _) in enumerate(rr) if lvl == 0)
    lead_mark = rr[k][2]
    t = round(lead_mark / 6)
    slots: List[int] = []  # 1 = mark
    for lvl, s, n in rr[k:]:
        if s + n >= len(env):  # trailing idle: whole slots only
            n -= n % t
        assert n % t == 0, f"RC-6 run of {n} cycles is not a whole number of t = {t}"
        slots += [1 - lvl] * (n // t)
    assert slots[:8] == [1] * 6 + [0] * 2, "RC-6 leader is not 6 t mark + 2 t space"
    pos, bits = 8, []
    for i in range(21):
        w = 2 if i == 4 else 1
        a, b = slots[pos], slots[pos + w]
        assert slots[pos:pos + w] == [a] * w and slots[pos + w:pos + 2 * w] == [b] * w and a != b, f"RC-6 cell {i}"
        bits.append(a)
        pos += 2 * w
    assert slots[pos:pos + 6] == [0] * 6, "no 6 t signal-free time after the frame"
    return {"t_us": t * CYCLE_NS / 1000, "lead": (lead_mark / US, rr[k + 1][2] / US), "start": bits[0],
            "mode": bits[1] * 4 + bits[2] * 2 + bits[3], "toggle": bits[4],
            "addr": int("".join(map(str, bits[5:13])), 2), "cmd": int("".join(map(str, bits[13:21])), 2)}


@cocotb.test()
async def test_census_ir_rc6(dut):
    """RC-6 mode 0: one frame, toggle 1, address 0x00 (TV), command 0x0C (standby). Checks the
    leader (6 t / 2 t), every edge on the t grid, start bit 1, mode 000, the double-width toggle
    bit, the 16 data bits, t = 444.44 us, and the 6 t signal-free time after the frame."""
    h = await boot(dut, {0: "ir_rc6_tx"}, host={0: [1, 0x00, 0x0C]})
    try:
        tr = await run(h, 8 * 22_222 + 20 * 44_444 + 2 * 44_444 + 134_100 + 2_000)
        rx = rc6_receive(bit(tr, "uo", 0))
        assert (rx["start"], rx["mode"], rx["toggle"], rx["addr"], rx["cmd"]) == (1, 0, 1, 0x00, 0x0C), f"RC-6 {rx}"
        assert abs(rx["t_us"] - RC6_T_US) / RC6_T_US < 1e-4, f"t = {rx['t_us']} us"
        dut._log.info(f"PASS test_census_ir_rc6: {rx}")
    finally:
        h.close()
