"""Census: Modbus RTU frames (`modbus_rtu_tx.pasm`) against an independent RTU receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import bit, boot, push_schedule, run, uart_decode

MB_BIT = 2604  # 19,201 baud at 50 MHz
CHAR = 11 * MB_BIT


def modbus_crc(data: List[int]) -> int:
    crc = 0xFFFF
    for b in data:
        crc ^= b
        for _ in range(8):
            crc = (crc >> 1) ^ 0xA001 if crc & 1 else crc >> 1
    return crc


def rtu_receive(wave: List[int]) -> List[dict]:
    """Independent Modbus RTU receiver (Modbus over Serial Line V1.02, 8E1): characters with even
    parity; a silence of more than 3.5 characters ends a frame; inside a frame no gap may exceed
    1.5 characters; the last two bytes are the CRC, low byte first."""
    chars = uart_decode(wave, MB_BIT, parity="even")
    assert all(c["parity_ok"] for c in chars), "Modbus parity error"
    frames: List[List[dict]] = []
    for c in chars:
        if frames and c["t"] - frames[-1][-1]["t"] - CHAR <= 1.5 * CHAR:
            frames[-1].append(c)
        else:
            if frames:
                assert c["t"] - frames[-1][-1]["t"] - CHAR >= 3.5 * CHAR, "gap between 1.5 and 3.5 chars"
            frames.append([c])
    out = []
    for f in frames:
        b = [c["value"] for c in f]
        out.append({"pdu": b[:-2], "crc_ok": modbus_crc(b[:-2]) == b[-2] | (b[-1] << 8),
                    "gaps": [y["t"] - x["t"] - CHAR for x, y in zip(f, f[1:])], "t0": f[0]["t"], "t1": f[-1]["t"]})
    return out


@cocotb.test()
async def test_census_modbus_rtu(dut):
    """Modbus RTU master: Read Holding Registers (11 03 00 6B 00 03, CRC 76 87 from the spec's
    example) then Write Single Register (01 06 00 01 00 03). Checks 8E1 at 19,200 baud, the CRC
    the firmware computes, inter-character gaps < 1.5 chars and the silence >= 3.5 chars."""
    f1 = [0x11, 0x03, 0x00, 0x6B, 0x00, 0x03]
    f2 = [0x01, 0x06, 0x00, 0x01, 0x00, 0x03]
    h = await boot(dut, {0: "modbus_rtu_tx"}, host={0: f1[:4]}, stream=True)
    try:
        pushes = push_schedule(0, f1[4:], 2_000, 30_000)
        pushes.update(push_schedule(0, f2, 300_000, 30_000))
        tr = await run(h, 300_000 + 10 * CHAR, pushes=pushes)
        fr = rtu_receive(bit(tr, "uo", 0))
        assert [f["pdu"] for f in fr] == [f1, f2], f"Modbus frames {fr}"
        assert all(f["crc_ok"] for f in fr), "Modbus CRC error"
        assert fr[1]["t0"] - fr[0]["t1"] - CHAR >= 3.5 * CHAR, "silence < 3.5 chars"
        gaps = sorted({g for f in fr for g in f["gaps"]})
        assert max(gaps) < 1.5 * CHAR, gaps
        dut._log.info(f"PASS test_census_modbus_rtu: 2 frames, CRC OK, inter-char gaps {gaps} cycles")
    finally:
        h.close()
