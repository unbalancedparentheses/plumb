"""Census: NEC infrared transmitter (`ir_nec_tx.pasm`) against an independent NEC receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import US, bit, boot, run, runs


def nec_receive(env: List[int]) -> dict:
    """Independent NEC receiver on the demodulated envelope (active low, as an IR receiver
    module outputs). From the NEC format: leader 9 ms mark + 4.5 ms space, then 32 bits LSB
    first, each a 562.5 us mark followed by a 562.5 us (0) or 1.6875 ms (1) space, then a 562.5 us
    stop mark. Returns the bytes and every mark and space length in us."""
    rr = [(lvl, n / US) for lvl, _, n in runs(env)]
    k = next(i for i, (lvl, _) in enumerate(rr) if lvl == 0)
    marks = [rr[i][1] for i in range(k, len(rr)) if rr[i][0] == 0]
    spaces = [rr[i][1] for i in range(k + 1, len(rr) - 1) if rr[i][0] == 1]
    lead_mark, lead_space = marks[0], spaces[0]
    bits = []
    for sp in spaces[1:]:
        if abs(sp - 562.5) <= 562.5 * 0.1:
            bits.append(0)
        elif abs(sp - 1687.5) <= 1687.5 * 0.1:
            bits.append(1)
        else:
            raise AssertionError(f"NEC space of {sp} us is neither a 0 nor a 1")
    data = [sum(bits[8 * j + i] << i for i in range(8)) for j in range(len(bits) // 8)]
    return {"lead": (lead_mark, lead_space), "marks": marks[1:], "spaces": spaces[1:],
            "bits": len(bits), "data": data}


@cocotb.test()
async def test_census_ir_nec(dut):
    """NEC: one frame, address 0x59, command 0x16 (with their inverses). Checks the leader
    (9 ms / 4.5 ms), 33 marks of 562.5 us, spaces of 562.5 us and 1.6875 ms, all exact to the
    cycle, the bytes and their inverses, and that pin 1 is always the inverse of pin 0."""
    frame = [0x59, 0xA6, 0x16, 0xE9]
    h = await boot(dut, {0: "ir_nec_tx"}, host={0: frame})
    try:
        tr = await run(h, 3_410_000)
        env, gate = bit(tr, "uo", 0), bit(tr, "uo", 1)
        assert all(a != b for a, b in zip(env, gate)), "pin 1 is not the inverse of pin 0"
        rx = nec_receive(env)
        assert rx["lead"] == (9000.0, 4500.0), f"leader {rx['lead']} us"
        assert rx["bits"] == 32 and rx["data"] == frame, f"NEC bytes {[hex(b) for b in rx['data']]}"
        assert rx["data"][0] ^ rx["data"][1] == 0xFF and rx["data"][2] ^ rx["data"][3] == 0xFF
        assert set(rx["marks"]) == {562.5} and len(rx["marks"]) == 33, f"marks {set(rx['marks'])}"
        assert set(rx["spaces"]) == {562.5, 1687.5}, f"spaces {set(rx['spaces'])}"
        dut._log.info(f"PASS test_census_ir_nec: addr 0x{frame[0]:02x} cmd 0x{frame[2]:02x}, "
                      f"leader {rx['lead']} us, marks 562.5 us, spaces {sorted(set(rx['spaces']))} us")
    finally:
        h.close()
