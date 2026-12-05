"""Census: LIN 2.x master frame (`lin_master_tx.pasm`) against an independent LIN slave receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import bit, boot, push_schedule, run, runs, uart_decode

TBIT_NOM = 50_000_000 / 19_200  # 2604.17 cycles


def lin_pid(ident: int) -> int:
    """LIN 2.x protected identifier: P0 = ID0^ID1^ID2^ID4, P1 = !(ID1^ID3^ID4^ID5)."""
    b = [(ident >> k) & 1 for k in range(6)]
    p0 = b[0] ^ b[1] ^ b[2] ^ b[4]
    p1 = 1 - (b[1] ^ b[3] ^ b[4] ^ b[5])
    return ident | (p0 << 6) | (p1 << 7)


def lin_enhanced_checksum(pid: int, data: List[int]) -> int:
    s = pid
    for d in data:
        s += d
        if s > 0xFF:
            s -= 0xFF
    return (~s) & 0xFF


def lin_receive(wave: List[int]) -> List[dict]:
    """Independent LIN slave: a dominant run of >= 11 nominal bit times is a break (the slave's
    threshold); the slave then measures the bit time on the sync field (falling edge of the start
    bit to the falling edge of bit 7: 8 bit times) and reads the PID and the following bytes
    with that bit time until the line stays recessive for more than 2 byte times or the next
    break."""
    frames = []
    rr = runs(wave)
    for k, (lvl, s, n) in enumerate(rr):
        if lvl != 0 or n < 11 * TBIT_NOM:
            continue
        delim = rr[k + 1][2]
        sync_start = rr[k + 1][1] + delim
        falls = [t for t in range(sync_start, min(len(wave), sync_start + int(12 * TBIT_NOM)))
                 if wave[t - 1] == 1 and wave[t] == 0]
        tbit = (falls[4] - falls[0]) / 8  # 0x55: start, b1, b3, b5, b7 start a low bit
        end = next((s2 for (l2, s2, n2) in rr[k + 2:]
                    if (l2 == 1 and n2 > 22 * tbit) or (l2 == 0 and n2 >= 11 * TBIT_NOM)), len(wave))
        by = uart_decode(wave, tbit, start=sync_start, end=end)
        frames.append({"break_tbit": n / tbit, "delim_tbit": delim / tbit, "tbit": tbit,
                       "bytes": [f["value"] for f in by], "t": [f["t"] for f in by]})
    return frames


@cocotb.test()
async def test_census_lin(dut):
    """LIN master: frame ID 0x10 with 4 data bytes, then ID 0x23 with 1. Checks break >= 13 Tbit,
    delimiter >= 1 Tbit, sync 0x55, the PID parity, the enhanced checksum, and the master's bit
    rate within +/- 0.5 % of 19,200 baud."""
    f1 = (0x10, [0x12, 0x34, 0xAB, 0xFF])
    f2 = (0x23, [0x80])
    q1 = [lin_pid(f1[0])] + f1[1]
    q2 = [lin_pid(f2[0])] + f2[1]
    h = await boot(dut, {0: "lin_master_tx"}, host={0: q1[:4]}, stream=True)
    try:
        pushes = push_schedule(0, q1[4:], 40_000, 100)
        pushes.update(push_schedule(0, q2, 225_000, 100))
        tr = await run(h, 430_000, pushes=pushes)  # idle tail: sigrok ends a frame after 2 idle bytes
        fr = lin_receive(bit(tr, "uo", 0))
        assert len(fr) == 2, f"{len(fr)} LIN frames"
        for f, (ident, data) in zip(fr, (f1, f2)):
            pid = lin_pid(ident)
            want = [0x55, pid] + data + [lin_enhanced_checksum(pid, data)]
            assert f["bytes"] == want, f"LIN frame {[hex(b) for b in f['bytes']]}, expected {[hex(b) for b in want]}"
            assert f["break_tbit"] >= 13 and f["delim_tbit"] >= 1, f"break {f['break_tbit']} delimiter {f['delim_tbit']} Tbit"
            assert abs(f["tbit"] / TBIT_NOM - 1) <= 0.005, f"Tbit {f['tbit']} cycles"
        dut._log.info(f"PASS test_census_lin: {[[hex(b) for b in f['bytes']] for f in fr]}, "
                      f"break {fr[0]['break_tbit']:.2f} Tbit, Tbit {fr[0]['tbit']} cycles")
    finally:
        h.close()
