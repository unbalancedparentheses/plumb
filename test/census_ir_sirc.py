"""Census: Sony SIRC infrared transmitter (`ir_sirc_tx.pasm`) against an independent receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import US, bit, boot, run, runs


def sirc_receive(env: List[int]) -> dict:
    """Independent SIRC receiver on the active-low envelope, from Sony's format: a 2.4 ms
    header mark and 0.6 ms space, then bits LSB first, each a 1.2 ms (1) or 0.6 ms (0) mark and
    a 0.6 ms space; the frame ends when no mark follows. 12-bit frames: 7-bit command, 5-bit
    address. Returns the lengths in us and the fields."""
    rr = [(lvl, n / US) for lvl, _, n in runs(env)]
    k = next(i for i, (lvl, _) in enumerate(rr) if lvl == 0)
    body = rr[k:]
    hdr = (body[0][1], body[1][1])
    marks = [n for lvl, n in body[2:] if lvl == 0]
    spaces = [n for lvl, n in body[2:-1] if lvl == 1]
    bits = []
    for m in marks:
        if abs(m - 1200) <= 1200 * 0.1:
            bits.append(1)
        elif abs(m - 600) <= 600 * 0.1:
            bits.append(0)
        else:
            raise AssertionError(f"SIRC mark of {m} us is neither a 0 nor a 1")
    return {"hdr": hdr, "marks": marks, "spaces": spaces, "bits": bits,
            "cmd": sum(b << i for i, b in enumerate(bits[:7])),
            "addr": sum(b << i for i, b in enumerate(bits[7:]))}


@cocotb.test()
async def test_census_ir_sirc(dut):
    """SIRC 12-bit: command 0x15 (power), address 0x01 (TV). Checks header 2.4/0.6 ms, 12 marks
    of exactly 0.6 or 1.2 ms, the 0.6 ms spaces between them, and the fields."""
    cmd, addr = 0x15, 0x01
    v = cmd | (addr << 7)
    h = await boot(dut, {0: "ir_sirc_tx"}, host={0: [12, v & 0xFF, v >> 8]})
    try:
        tr = await run(h, 150_000 + 12 * 90_000 + 30_000)
        env, gate = bit(tr, "uo", 0), bit(tr, "uo", 1)
        assert all(a != b for a, b in zip(env, gate)), "pin 1 is not the inverse of pin 0"
        rx = sirc_receive(env)
        assert rx["hdr"] == (2400.0, 600.0), f"SIRC header {rx['hdr']} us"
        assert len(rx["bits"]) == 12 and (rx["cmd"], rx["addr"]) == (cmd, addr), f"SIRC {rx}"
        assert set(rx["marks"]) <= {600.0, 1200.0} and set(rx["spaces"]) == {600.0}, f"SIRC {rx}"
        dut._log.info(f"PASS test_census_ir_sirc: command 0x{cmd:02x}, address 0x{addr:02x}, header {rx['hdr']} us")
    finally:
        h.close()
