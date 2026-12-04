"""Census: Futaba S.BUS frame (`sbus_tx.pasm`) against an independent S.BUS decoder."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import bit, boot, push_schedule, run, uart_decode

SB_BIT = 500  # 100 kbaud at 50 MHz


def sbus_pack(ch: List[int], flags: int) -> List[int]:
    v = sum((c & 0x7FF) << (11 * k) for k, c in enumerate(ch))
    return [0x0F] + [(v >> (8 * k)) & 0xFF for k in range(22)] + [flags, 0x00]


def sbus_decode(wave: List[int]) -> List[dict]:
    """Independent S.BUS receiver: inverted 8E2 at 100 kbaud; a frame is 25 bytes starting with
    0x0F and ending with 0x00; 16 channels of 11 bits LSB first, then flags (CH17, CH18, frame
    lost, failsafe)."""
    chars = uart_decode(wave, SB_BIT, parity="even", stops=2, idle=0)
    assert all(c["parity_ok"] for c in chars), "S.BUS parity error"
    b = [c["value"] for c in chars]
    out = []
    for i in range(0, len(b) - 24, 25):
        fr = b[i:i + 25]
        assert fr[0] == 0x0F and fr[24] == 0x00, f"S.BUS header/footer {fr[0]:#x} {fr[24]:#x}"
        v = sum(x << (8 * k) for k, x in enumerate(fr[1:23]))
        out.append({"ch": [(v >> (11 * k)) & 0x7FF for k in range(16)], "flags": fr[23],
                    "t": [c["t"] for c in chars[i:i + 25]]})
    return out


@cocotb.test()
async def test_census_sbus(dut):
    """S.BUS: one 25-byte frame with 16 distinct channel values and the failsafe flag, streamed.
    Checks inverted 8E2 at 100 kbaud exactly, the parity the firmware computes, the channel
    values and the frame time (< 3.1 ms, so a 7 ms high-speed frame period fits)."""
    ch = [172, 992, 1811, 0, 2047, 1024, 1, 1500, 300, 600, 900, 1200, 1400, 1600, 1800, 2000]
    frame = sbus_pack(ch, 0x08)
    h = await boot(dut, {0: "sbus_tx"}, host={0: frame[:4]}, stream=True)
    try:
        tr = await run(h, 25 * 1040 * 6 // 1 + 2_000, pushes=push_schedule(0, frame[4:], 1_000, 6_100))
        fr = sbus_decode(bit(tr, "uo", 0))
        assert len(fr) == 1 and fr[0]["ch"] == ch and fr[0]["flags"] == 0x08, f"S.BUS decoded {fr}"
        t = fr[0]["t"]
        dur = (t[-1] - t[0] + 12 * SB_BIT) / 50_000
        assert dur < 3.1, f"frame {dur} ms"
        dut._log.info(f"PASS test_census_sbus: 16 channels + failsafe, frame {dur:.3f} ms")
    finally:
        h.close()
