"""Census: SAE J1850 VPW transmitter (`j1850_vpw_tx.pasm`) against an independent receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import US, bit, boot, push_schedule, run, runs


def j1850_crc(data: List[int]) -> int:
    """SAE J1850 CRC-8: polynomial 0x1D, initial 0xFF, MSB first, result inverted."""
    crc = 0xFF
    for b in data:
        crc ^= b
        for _ in range(8):
            crc = ((crc << 1) ^ 0x1D) & 0xFF if crc & 0x80 else (crc << 1) & 0xFF
    return crc ^ 0xFF


def vpw_receive(wave: List[int]) -> List[dict]:
    """Independent J1850 VPW 1x receiver with the SAE J1850 receive windows: SOF active
    163..239 us; a symbol of 34..96 us is short, 97..163 us long; passive short or active long is
    a 0, passive long or active short a 1; a passive time of 163 us or more ends the data (EOD).
    Returns per frame its bytes, every symbol length (us) and the passive time after it."""
    frames: List[dict] = []
    rr = runs(wave)
    k = 0
    while k < len(rr):
        lvl, s, n = rr[k]
        us = n / US
        if lvl == 1 and 163 <= us <= 239:
            f = {"sof_us": us, "bits": [], "symbols": [], "t": s}
            k += 1
            while k < len(rr):
                lvl, s, n = rr[k]
                us = n / US
                if lvl == 0 and us >= 163:
                    f["eod_us"] = us
                    break
                assert 34 <= us <= 163, f"VPW symbol of {us} us at {s}"
                long_ = us >= 97
                f["bits"].append(int(long_) if lvl == 0 else int(not long_))
                f["symbols"].append(us)
                k += 1
            assert len(f["bits"]) % 8 == 0, f"{len(f['bits'])} bits is not whole bytes"
            f["bytes"] = [sum(b << (7 - i) for i, b in enumerate(f["bits"][j:j + 8])) for j in range(0, len(f["bits"]), 8)]
            frames.append(f)
        k += 1
    return frames


@cocotb.test()
async def test_census_j1850_vpw(dut):
    """Two requests with their CRC bytes, streamed: OBD-II mode 9 PID 2 (VIN, 68 6A F1 09 02) and
    an enhanced mode 0x22 read (6C 10 F1 22 11 5C). (Not mode 1: sigrok's decoder 0.5.3 stops on a
    mode 1 frame that carries a PID byte, a bug in its PID annotation.) The receiver checks SOF, each symbol against the receive windows and the exact
    nominal 64/128 us, the CRC, and that the bus is passive >= 300 us (IFS) between frames."""
    f1 = [0x68, 0x6A, 0xF1, 0x09, 0x02]
    f2 = [0x6C, 0x10, 0xF1, 0x22, 0x11, 0x5C]
    f1, f2 = f1 + [j1850_crc(f1)], f2 + [j1850_crc(f2)]
    h = await boot(dut, {0: "j1850_vpw_tx"}, host={0: f1[:4]}, stream=True)
    try:
        pushes = push_schedule(0, f1[4:], 60_000, 50_000)
        start2 = 10_000 + 6 * 8 * 6_400 + 25_000
        pushes.update(push_schedule(0, f2[:4], start2, 100))
        pushes.update(push_schedule(0, f2[4:], start2 + 60_000, 50_000))
        tr = await run(h, start2 + 10_000 + 7 * 8 * 6_400 + 25_000, pushes=pushes)
        fr = vpw_receive(bit(tr, "uo", 0))
        assert [f["bytes"] for f in fr] == [f1, f2], f"frames {[[hex(x) for x in f['bytes']] for f in fr]}"
        for f in fr:
            assert j1850_crc(f["bytes"][:-1]) == f["bytes"][-1], "CRC"
            assert f["sof_us"] == 200.0, f"SOF {f['sof_us']} us"
            assert set(f["symbols"]) == {64.0, 128.0}, f"symbols {sorted(set(f['symbols']))} us"
        gap = (fr[1]["t"] - fr[0]["t"]) / US - fr[0]["sof_us"] - sum(fr[0]["symbols"])
        assert gap >= 300, f"passive between frames {gap} us (IFS >= 300 us)"
        dut._log.info(f"PASS test_census_j1850_vpw: {[[hex(x) for x in f['bytes']] for f in fr]}, gap {gap} us")
    finally:
        h.close()
