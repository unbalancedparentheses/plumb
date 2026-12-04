"""Census: FlexRay frame transmitter (`flexray_tx.pasm`), 10 Mbit/s, against an independent
receiver working on the TxD/TxEN pins."""
from __future__ import annotations

from typing import Dict, List

import cocotb

from census_common import bit, boot, push_schedule, run

BIT = 5  # cycles per bit at 10 Mbit/s


# ---------------------------------------------------------------- host side: the frame bytes
def _crc_int(value: int, nbits: int, poly: int, width: int, init: int) -> int:
    reg = init
    for i in range(nbits - 1, -1, -1):
        fb = ((reg >> (width - 1)) & 1) ^ ((value >> i) & 1)
        reg = (reg << 1) & ((1 << width) - 1)
        if fb:
            reg ^= poly
    return reg


def host_frame(fid: int, cycle: int, payload: List[int]) -> List[int]:
    """Static data frame, channel A: reserved 0, PPI 0, null frame indicator 1 (data), sync 0,
    startup 0, frame ID, payload length in 2-byte words, header CRC-11 (x^11+x^9+x^8+x^7+x^2+1,
    init 0x01A, over sync, startup, ID, length), cycle count; payload; frame CRC-24
    (poly 0x5D6DCB, init 0xFEDCBA for channel A, over header and payload)."""
    assert len(payload) % 2 == 0
    words = len(payload) // 2
    hcrc = _crc_int((0 << 19) | (0 << 18) | (fid << 7) | words, 20, 0x385, 11, 0x01A)
    header = (0b00100 << 35) | (fid << 24) | (words << 17) | (hcrc << 6) | cycle
    body = header
    for b in payload:
        body = (body << 8) | b
    nb = 40 + 8 * len(payload)
    fcrc = _crc_int(body, nb, 0x5D6DCB, 24, 0xFEDCBA)
    full = (body << 24) | fcrc
    n = nb // 8 + 3
    return [(full >> (8 * (n - 1 - k))) & 0xFF for k in range(n)]


# ---------------------------------------------------------------- far end: the receiver
def _crc_bits(bits: List[int], taps: List[int], width: int, init: int) -> List[int]:
    """Bit-list LFSR, taps = exponents of the generator below x^width."""
    reg = [(init >> (width - 1 - k)) & 1 for k in range(width)]  # reg[0] = MSB
    for b in bits:
        fb = reg[0] ^ b
        reg = reg[1:] + [0]
        if fb:
            for e in taps:
                reg[width - 1 - e] ^= 1
    return reg


def receive(txd: List[int], txen_n: List[int], t_from: int) -> dict:
    """Decode one frame from the TxD/TxEN_n pins starting at t_from, as a FlexRay node would
    (TSS, FSS, BSS-synchronised bit strobing at the bit centre, FES), check every TxD edge lies
    on the 5-cycle bit grid, TxEN_n covers exactly TSS..FES, and check both CRCs."""
    errs: List[str] = []
    t_s = next(t for t in range(t_from, len(txd)) if txd[t - 1] == 1 and txd[t] == 0)
    t_f = next(t for t in range(t_s, len(txd)) if txd[t] == 1)
    tss_bits = (t_f - t_s) / BIT
    if not 3 <= tss_bits <= 15:
        errs.append(f"TSS {tss_bits} bits")
    sample = lambda t0, k: txd[t0 + BIT * k + BIT // 2]
    if sample(t_f, 0) != 1:
        errs.append("FSS")
    bits: List[int] = []
    cell = t_f + BIT
    nbytes = 8
    k = 0
    while k < nbytes:
        fall = cell + BIT
        if not (txd[fall - 1] == 1 and txd[fall] == 0):
            errs.append(f"byte {k}: BSS falling edge not at {fall}")
        if sample(cell, 0) != 1 or sample(cell, 1) != 0:
            errs.append(f"byte {k}: BSS")
        bits += [sample(fall + BIT, j) for j in range(8)]
        cell += 10 * BIT
        k += 1
        if k == 3:
            nbytes = 5 + 2 * int("".join(map(str, bits[16:23])), 2) + 3
    if sample(cell, 0) != 0 or sample(cell, 1) != 1:
        errs.append("FES")
    t_end = cell + 2 * BIT
    for e in [t for t in range(t_s, t_end + 1) if txd[t] != txd[t - 1]]:
        if (e - t_f) % BIT:
            errs.append(f"edge at {e} off the bit grid by {(e - t_f) % BIT}")
    low = [t for t in range(t_from, t_end + 40) if txen_n[t] == 0]
    if not low or low[0] != t_s or low[-1] != t_end - 1 or len(low) != t_end - t_s:
        errs.append(f"TxEN_n low {low[:1]}..{low[-1:]} vs frame {t_s}..{t_end - 1}")
    if any(txd[t] != 1 for t in range(t_end, min(len(txd), t_end + 11 * BIT))):
        errs.append("bus not idle for the channel idle delimiter")
    num = lambda a, b: int("".join(map(str, bits[a:b])), 2)
    hcrc_ok = _crc_bits(bits[3:23], [9, 8, 7, 2, 0], 11, 0x01A) == bits[23:34]
    fcrc_ok = _crc_bits(bits[:-24], [22, 20, 19, 18, 16, 14, 13, 11, 10, 8, 7, 6, 3, 1, 0], 24, 0xFEDCBA) == bits[-24:]
    return {"id": num(5, 16), "words": num(16, 23), "cycle": num(34, 40), "nf": bits[2],
            "payload": [num(40 + 8 * i, 48 + 8 * i) for i in range(2 * num(16, 23))],
            "hcrc_ok": hcrc_ok, "fcrc_ok": fcrc_ok, "tss_bits": tss_bits, "t_end": t_end, "errors": errs}


@cocotb.test()
async def test_census_flexray(dut):
    """Two static frames at 10 Mbit/s, each started by a slot trigger: ID 5, cycle 3, 8 payload
    bytes (16 frame bytes: the most the host link can stream); ID 33, cycle 4, 2 payload bytes."""
    frames = [(5, 3, [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80]), (33, 4, [0xA5, 0x5A])]
    pushes: Dict[int, int] = {}
    triggers, host0 = [], None
    t = 0
    for fid, cyc, pl in frames:
        seq = host_frame(fid, cyc, pl)
        seq = [len(seq)] + seq
        trig = t + 4 * 64 + 20
        cons = [t + 80] + [trig + 1 + 81 + 50 * k for k in range(len(seq) - 1)]  # N, then byte k
        if host0 is None:
            host0, first, at = seq[:4], 4, [None] * 4  # queued before the lanes start
        else:
            first, at = 0, []
        for i in range(first, len(seq)):
            p = max(t if not at or at[-1] is None else at[-1] + 64, cons[i - 4] + 5 - 64 if i >= 4 else 0)
            assert p + 64 <= cons[i] - 5, f"frame byte {i} cannot be streamed in time"
            at.append(p)
            pushes.update(push_schedule(0, [seq[i]], p, 64))
        triggers.append(trig)
        t = cons[-1] + 50 + 15 * BIT
    h = await boot(dut, {0: "flexray_tx"}, host={0: host0}, stream=True)
    try:
        def peer(t, uo, uio_out, uio_oe):
            return (8 if any(tr <= t < tr + 40 for tr in triggers) else 0), 0

        tr = await run(h, t, peer=peer, pushes=pushes)
        txd, txen = bit(tr, "uo", 0), bit(tr, "uo", 1)
        got, frm = [], 0
        for fid, cyc, pl in frames:
            r = receive(txd, txen, frm + 1)
            got.append(r)
            frm = r["t_end"]
        for r, (fid, cyc, pl) in zip(got, frames):
            assert not r["errors"], r["errors"][:5]
            assert (r["id"], r["cycle"], r["payload"], r["nf"]) == (fid, cyc, pl, 1), r
            assert r["hcrc_ok"] and r["fcrc_ok"], r
        dut._log.info(f"PASS test_census_flexray: {[(r['id'], r['cycle'], r['payload'], r['tss_bits']) for r in got]}"
                      f" ({h.cycle} cycles)")
    finally:
        h.close()
