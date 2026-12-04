"""Census: Philips RC-5 infrared transmitter (`ir_rc5_tx.pasm`) against an independent receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import CYCLE_NS, bit, boot, run, runs

RC5_HALF_US = 888.89  # 32 periods of the 36 kHz carrier


def rc5_receive(env: List[int]) -> dict:
    """Independent RC-5 receiver on the active-low envelope: the first bit (S1) is always 1, a
    space then a mark, so the first mark starts half a bit into the frame. Measures the half-bit
    from the runs (every run must be one or two half bits), then reads 14 bi-phase cells, MSB
    first (1 = space then mark, 0 = mark then space)."""
    rr = runs(env)
    first = next(s for lvl, s, _ in rr if lvl == 0)
    inner = [n for lvl, s, n in rr if s >= first and s + n < len(env)]
    half = min(inner)
    assert all(n in (half, 2 * half) for n in inner), f"RC-5 runs {sorted(set(inner))} not 1 or 2 half bits"
    t0 = first - half
    bits = []
    for i in range(14):
        a = env[t0 + 2 * i * half + half // 2]
        b = env[t0 + 2 * i * half + 3 * half // 2]
        assert a != b, f"RC-5 cell {i} has no mid-bit transition"
        bits.append(1 if (a, b) == (1, 0) else 0)
    return {"half_us": half * CYCLE_NS / 1000, "bits": bits,
            "toggle": bits[2], "addr": int("".join(map(str, bits[3:8])), 2),
            "cmd": int("".join(map(str, bits[8:14])), 2)}


@cocotb.test()
async def test_census_ir_rc5(dut):
    """RC-5: one frame, toggle 1, address 5, command 53. Checks the 14 bi-phase cells, the start
    bits, that every edge is on the half-bit grid, and the half bit (888.88 us) against RC-5's
    888.89 us."""
    bits = [1, 1, 1] + [int(c) for c in f"{5:05b}"] + [int(c) for c in f"{53:06b}"]
    b0 = int("".join(map(str, bits[:8])), 2)
    b1 = int("".join(map(str, bits[8:])), 2) << 2
    h = await boot(dut, {0: "ir_rc5_tx"}, host={0: [b0, b1]})
    try:
        tr = await run(h, 14 * 88_888 + 20_000)
        env, gate = bit(tr, "uo", 0), bit(tr, "uo", 1)
        assert all(a != b for a, b in zip(env, gate)), "pin 1 is not the inverse of pin 0"
        rx = rc5_receive(env)
        assert rx["bits"] == bits, f"RC-5 bits {rx['bits']}"
        assert (rx["toggle"], rx["addr"], rx["cmd"]) == (1, 5, 53)
        assert abs(rx["half_us"] - RC5_HALF_US) / RC5_HALF_US < 1e-4, f"half bit {rx['half_us']} us"
        dut._log.info(f"PASS test_census_ir_rc5: toggle 1, address 5, command 53, half bit {rx['half_us']} us")
    finally:
        h.close()
