"""Census: CAN FD transmitter with bit-rate switch (`canfd_tx.pasm`), 500 kbit/s / 2 Mbit/s,
against an independent sampling CAN FD receiver."""
from __future__ import annotations

from typing import Dict, List, Tuple

import cocotb

from census_common import boot, push_schedule, run

NOM, FAST, SP_NOM, SP_FAST = 100, 25, 80, 20  # cycles per bit and sample point (80 %)
GRAY = [0b000, 0b001, 0b011, 0b010, 0b110, 0b111, 0b101, 0b100]
DLC_LEN = [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 16, 20, 24, 32, 48, 64]


# ---------------------------------------------------------------- host side: the bit stream
def _crc17_lfsr(bits: List[int]) -> int:
    crc = 1 << 16
    for b in bits:
        fb = ((crc >> 16) & 1) ^ b
        crc = (crc << 1) & 0x1FFFF
        if fb:
            crc ^= 0x1685B
    return crc


def host_frame(ident: int, data: List[int]) -> Tuple[List[int], List[int]]:
    """CAN FD base frame (FBFF) with BRS=1, ESI=0, as the host pre-computes it: returns the
    stuffed bits SOF..res (sent nominal) and ESI..last CRC bit (sent fast); BRS is sent by the
    program between them."""
    dlc = DLC_LEN.index(len(data))
    assert dlc <= 10, "CRC-17 frames only"
    raw = [0] + [(ident >> (10 - k)) & 1 for k in range(11)] + [0, 0, 1, 0, 1, 0]
    raw += [(dlc >> (3 - k)) & 1 for k in range(4)]
    raw += [(b >> (7 - k)) & 1 for b in data for k in range(8)]
    stuffed, run_v, run_n, nstuff, where = [], None, 0, 0, []
    for b in raw:
        where.append(len(stuffed))
        stuffed.append(b)
        run_n = run_n + 1 if b == run_v else 1
        run_v = b
        if run_n == 5:
            stuffed.append(1 - b)
            nstuff += 1
            run_v, run_n = 1 - b, 1
    assert run_n < 5 and stuffed[-1] == raw[-1], "data ends in a stuff position: not handled"
    sc = GRAY[nstuff % 8]
    scb = [(sc >> 2) & 1, (sc >> 1) & 1, sc & 1]
    scb.append(sum(scb) & 1)  # parity: even over the 4 bits
    crc = _crc17_lfsr(stuffed + scb)
    field = scb + [(crc >> (16 - k)) & 1 for k in range(17)]
    crcf: List[int] = []
    for i, b in enumerate(field):
        if i % 4 == 0:
            crcf.append(1 - (crcf[-1] if crcf else stuffed[-1]))  # fixed stuff bit
        crcf.append(b)
    brs = where[16]  # no stuff bit can sit next to BRS: res = 0, BRS = 1, ESI = 0
    assert stuffed[brs - 1:brs + 2] == [0, 1, 0]
    return stuffed[:brs], stuffed[brs + 1:] + crcf


def pack(bits: List[int]) -> List[int]:
    out = []
    for i in range(0, len(bits), 8):
        chunk = bits[i:i + 8] + [1] * (8 - len(bits[i:i + 8]))
        out.append(sum(b << (7 - k) for k, b in enumerate(chunk)))
    return out


# ---------------------------------------------------------------- far end: the receiver
class CanFdReceiver:
    """Independent CAN FD receiver (ISO 11898-1:2015 rules as we know them): hard sync on SOF,
    resynchronisation on every recessive-to-dominant edge, sampling at 80 % of the bit, data
    bit rate from the BRS sample point to the CRC delimiter sample point (when BRS = 1);
    dynamic destuffing SOF..data, fixed stuff bits in the CRC field, Gray-coded stuff count with
    parity, CRC-17 (x^17+x^16+x^14+x^13+x^11+x^6+x^4+x^3+x+1, initial value 1 << 16) over the
    stuffed bits and the stuff count. Drives the ACK slot dominant after a good frame. Records
    the phase error of every edge against the bit grid."""

    def __init__(self):
        self.t = 0
        self.prev = 1
        self.idle_ok = 0
        self.state = "idle"
        self.frames: List[dict] = []
        self.errors: List[str] = []
        self.phase_err: List[int] = []
        self.ack_from = self.ack_to = -1

    def _new_frame(self, t: int):
        self.state = "frame"
        self.nxt, self.bitlen, self.sp = t, NOM, SP_NOM
        self.raw: List[int] = []      # SOF..data with stuff bits
        self.bits: List[int] = []     # destuffed
        self.run_v, self.run_n, self.nstuff = None, 0, 0
        self.crcf: List[int] = []
        self.phase = "head"
        self.f: dict = {}

    def step(self, bus: int) -> int:
        t = self.t
        if self.state == "idle":
            self.idle_ok = self.idle_ok + 1 if bus else 0
            if self.prev and not bus and self.idle_ok >= 0:
                self._new_frame(t)
        elif self.state == "frame":
            if bus != self.prev:
                if t != self.nxt:
                    self.phase_err.append(t - self.nxt)
                if not bus:
                    self.nxt = t  # resynchronise
            if t == self.nxt + self.sp:
                self._sample(bus, t)
        self.prev = bus
        self.t += 1
        return 0 if self.ack_from <= t + 1 < self.ack_to else 1  # bus level seen next cycle

    def _sample(self, b: int, t: int) -> None:
        nxt = self.nxt + self.bitlen
        f = self.f
        if self.phase == "head":
            if self.run_n == 5:  # stuff bit
                if b == self.run_v:
                    self.errors.append(f"t={t}: stuff error")
                self.raw.append(b)
                self.nstuff += 1
                self.run_v, self.run_n = b, 1
                self.nxt = nxt
                return
            self.raw.append(b)
            self.run_n = self.run_n + 1 if b == self.run_v else 1
            self.run_v = b
            self.bits.append(b)
            n = len(self.bits)
            if n == 17 and self.bits[14] == 1 and b == 1:  # BRS sampled: data bit rate
                nxt, self.bitlen, self.sp = t + (FAST - SP_FAST), FAST, SP_FAST
                f["brs_t"] = t
            if n == 22:
                f["dlc"] = int("".join(map(str, self.bits[18:22])), 2)
                f["len"] = DLC_LEN[f["dlc"]]
            if n >= 22 and n == 22 + 8 * f["len"]:
                self.phase = "crc"
        elif self.phase == "crc":
            self.crcf.append(b)
            if len(self.crcf) == 27:
                self._check_crc()
                self.phase = "delim"
        elif self.phase == "delim":
            if b != 1:
                self.errors.append("CRC delimiter dominant")
            nxt, self.bitlen, self.sp = t + (NOM - SP_NOM), NOM, SP_NOM  # back to nominal
            f["delim_t"] = t
            if f.get("crc_ok"):
                self.ack_from, self.ack_to = nxt, nxt + NOM
            self.phase, self.tail = "tail", []
        elif self.phase == "tail":
            self.tail.append(b)
            if len(self.tail) == 9:  # ACK slot, ACK delimiter, EOF
                f["ack"] = self.tail[0] == 0
                if self.tail[1:] != [1] * 8:
                    self.errors.append(f"ACK delimiter / EOF not recessive: {self.tail}")
                self.frames.append(f)
                self.state = "idle"
                self.idle_ok = 0
        self.nxt = nxt

    def _check_crc(self) -> None:
        f, c = self.f, self.crcf
        prev = self.raw[-1]
        field = []
        for i, b in enumerate(c):
            if i % 5 == 0:
                if b == prev:
                    self.errors.append(f"fixed stuff bit {i // 5} not the complement")
            else:
                field.append(b)
            prev = b
        sc, par, crc_bits = field[:3], field[3], field[4:]
        if (sum(sc) + par) & 1:
            self.errors.append("stuff count parity")
        f["stuff_count_ok"] = GRAY.index(int("".join(map(str, sc)), 2)) == self.nstuff % 8
        # remainder of the whole sequence (stuffed bits, stuff count, CRC) must be zero
        reg = 1 << 16
        for b in self.raw + sc + [par] + crc_bits:
            top = (reg >> 16) & 1
            reg = ((reg << 1) & 0x1FFFF) | 0
            if top ^ b:
                reg ^= 0x1685B
        f["crc_ok"] = reg == 0 and f["stuff_count_ok"]
        f["crc"] = int("".join(map(str, crc_bits)), 2)
        f["id"] = int("".join(map(str, self.bits[1:12])), 2)
        f["fdf_brs_esi"] = (self.bits[14], self.bits[16], self.bits[17])
        n = f["len"]
        f["data"] = [int("".join(map(str, self.bits[22 + 8 * k:30 + 8 * k])), 2) for k in range(n)]
        f["nstuff"] = self.nstuff


@cocotb.test()
async def test_census_canfd(dut):
    """Two CAN FD frames (ID 0x123, 8 bytes, 6 stuff bits; ID 0x0A5, 2 bytes, 1) with BRS: nominal 2 us bits,
    data phase 500 ns bits. The receiver must decode ID, DLC, data, stuff count and CRC-17 with
    every edge exactly on its bit grid, and the program must report the ACK."""
    # payloads chosen so that no five equal bits run across a fixed stuff bit in the first 17
    # CRC-field bits: sigrok's can decoder destuffs that region dynamically and would drop the
    # fixed stuff bit (legal ISO CAN FD; our receiver handles it, sigrok does not)
    frames = [(0x123, [0x11, 0x22, 0x33, 0x44, 0x00, 0x00, 0xFF, 0x00]), (0x0A5, [0xC3, 0x00])]
    rx = CanFdReceiver()
    pushes: Dict[int, int] = {}
    t0, starts = 10, []
    for ident, data in frames:
        a, fbits = host_frame(ident, data)
        seq = [len(a)] + pack(a) + [len(fbits)] + pack(fbits)
        # consumption times, relative to the first frame byte landing (s): A_j at 800 j,
        # N_f and its first byte at 100 len(a), F_j 85 + 200 j cycles after that
        s = t0 + 128
        na = len(pack(a))
        cons = [s - 64, s] + [s + 800 * j for j in range(1, na)]
        sb = s + 100 * len(a) + 10
        cons += [sb, sb] + [sb + 85 + 200 * j for j in range(1, len(pack(fbits)))]
        at = [t0, t0 + 64]
        for i in range(2, len(seq)):
            p = max(at[-1] + 64, (cons[i - 4] + 10 - 64) if i >= 4 else 0)
            assert p + 64 <= cons[i] - 10, f"byte {i} cannot be streamed in time"
            at.append(p)
        for b, p in zip(seq, at):
            pushes.update(push_schedule(2, [b], p, 64))
        starts.append(s)
        t0 = s + 100 * len(a) + 85 + 25 * len(fbits) + 40 + 1300
    h = await boot(dut, {2: "canfd_tx"}, stream=True)
    try:
        def peer(t, uo, uio_out, uio_oe):
            tx = 0 if (uio_oe & 1) and not (uio_out & 1) else 1
            ack = rx.step(peer.bus)
            peer.bus = tx & ack
            return 0, peer.bus
        peer.bus = 1
        await run(h, t0, peer=peer, pushes=pushes, uio_in=1)
        acks = await h.read_host_tx(2)
        got = [(f["id"], f["data"]) for f in rx.frames]
        assert got == frames, f"frames {rx.frames}, errors {rx.errors[:4]}"
        assert all(f["crc_ok"] and f["stuff_count_ok"] and f["ack"] for f in rx.frames), rx.frames
        assert all(f["fdf_brs_esi"] == (1, 1, 0) for f in rx.frames)
        assert not rx.errors, rx.errors[:5]
        assert not rx.phase_err, f"edges off the bit grid by {sorted(set(rx.phase_err))[:10]} cycles"
        assert acks == 0x00, f"ACK report {acks:#x}"
        dut._log.info(f"PASS test_census_canfd: {[(hex(f['id']), f['data'], hex(f['crc']), f['nstuff']) for f in rx.frames]}"
                      f" ({h.cycle} cycles)")
    finally:
        h.close()
