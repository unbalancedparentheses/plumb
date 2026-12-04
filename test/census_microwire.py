"""Census: Microwire host (`microwire_host.pasm`) against an independent 93C46 (x16) EEPROM."""
from __future__ import annotations

from typing import Dict, List, Sequence

import cocotb

from census_common import US, boot, push_schedule, run
from rp2350_loader import make_host_rx_cmd


class Eeprom93C46:
    """Independent 93C46 serial EEPROM, x16 organisation (64 words, 6 address bits), from the
    datasheet. Instructions after a start bit (DI = 1 on an SK rise with CS high): READ 10 A5..A0
    (dummy 0, then D15..D0, sequential), WRITE 01 A5..A0 D15..D0, EWEN 00 11xxxx, EWDS 00 00xxxx.
    A WRITE programs on CS falling if enabled; during the write cycle (tWC) a CS high shows
    the status on DO: 0 busy, 1 ready. DO changes tPD after an SK rise and is high-Z (pull-up,
    1) while CS is low. Checks typical datasheet minimums (Microchip 93LC46B, 2.5 V class):
    SK high and low >= 450 ns, SK period >= 1 us (fSK <= 1 MHz), DI setup and hold >= 100 ns,
    CS setup before SK >= 50 ns, CS low between instructions >= 250 ns."""

    TPD = 20  # 400 ns
    TSV = 10  # 200 ns, CS high to status valid

    def __init__(self, twc_us: int = 1500):
        self.twc = twc_us * US
        self.mem = [0xFFFF] * 64
        self.ewen = False
        self.prev = (0, 0, 0)
        self.t = 0
        self.do = 1
        self.do_at: List[tuple] = []  # (time, level)
        self.busy_until = -1
        self.status = False
        self.started = False
        self.bits: List[int] = []
        self.reading = None
        self.read_bit = 0
        self.pending_write = None
        self.last_rise = self.last_fall = self.last_di = -10**9
        self.cs_rise = self.cs_fall = -10**9
        self.log: List[str] = []
        self.errors: List[str] = []
        self.rise_count = 0

    def _err(self, msg: str) -> None:
        self.errors.append(f"t={self.t}: {msg}")

    def step(self, cs: int, sk: int, di: int) -> int:
        t = self.t
        pcs, psk, pdi = self.prev
        if di != pdi:
            self.last_di = t
            if cs and sk and t - self.last_rise < 5:
                self._err(f"DI hold {(t - self.last_rise) * 20} ns < 100 ns")
        if cs and not pcs:
            if t - self.cs_fall < 13:
                self._err(f"CS low {(t - self.cs_fall) * 20} ns < 250 ns")
            self.cs_rise = t
            self.started, self.bits, self.reading = False, [], None
            self.status = t < self.busy_until
            if self.status:
                self.do_at.append((t + self.TSV, 0))
        if not cs and pcs:
            self.cs_fall = t
            self.do_at = [(t, 1)]
            if self.pending_write is not None:
                addr, word = self.pending_write
                self.mem[addr] = word
                self.busy_until = t + self.twc
                self.log.append(f"WRITE {addr} {word:04x}")
                self.pending_write = None
            self.status = False
        if self.status and t >= self.busy_until and self.do == 0 and not self.do_at:
            self.do_at.append((t, 1))
            self.log.append(f"READY after {(t - self.cs_rise) / US:.0f} us of BUSY")
        if cs and sk and not psk:  # SK rise
            if t - self.last_fall < 23 and self.rise_count:
                self._err(f"SK low {(t - self.last_fall) * 20} ns < 450 ns")
            if t - self.last_rise < 50:
                self._err(f"SK period {(t - self.last_rise) * 20} ns < 1 us")
            if t - self.last_di < 5:
                self._err(f"DI setup {(t - self.last_di) * 20} ns < 100 ns")
            if t - self.cs_rise < 3:
                self._err("CS setup < 50 ns")
            self.last_rise = t
            self.rise_count += 1
            self._clock(di)
        if pcs and not sk and psk:  # SK fall
            if t - self.last_rise < 23:
                self._err(f"SK high {(t - self.last_rise) * 20} ns < 450 ns")
            self.last_fall = t
        while self.do_at and self.do_at[0][0] <= t:
            self.do = self.do_at.pop(0)[1]
        self.prev = (cs, sk, di)
        self.t += 1
        return self.do

    def _clock(self, di: int) -> None:
        if self.status:
            return
        if self.reading is not None:
            word = self.mem[self.reading]
            self.do_at.append((self.t + self.TPD, (word >> (15 - self.read_bit)) & 1))
            self.read_bit += 1
            if self.read_bit == 16:
                self.read_bit, self.reading = 0, (self.reading + 1) % 64
            return
        if not self.started:
            self.started = di == 1
            return
        self.bits.append(di)
        if len(self.bits) == 8:
            op = self.bits[0] * 2 + self.bits[1]
            addr = sum(b << (5 - k) for k, b in enumerate(self.bits[2:8]))
            if op == 2:
                self.reading, self.read_bit = addr, 0
                self.do_at.append((self.t + self.TPD, 0))  # dummy 0
                self.log.append(f"READ {addr}")
            elif op == 0:
                if addr >> 4 == 3:
                    self.ewen = True
                    self.log.append("EWEN")
                elif addr >> 4 == 0:
                    self.ewen = False
                    self.log.append("EWDS")
        if len(self.bits) == 24 and self.bits[0] == 0 and self.bits[1] == 1 and self.ewen:
            addr = sum(b << (5 - k) for k, b in enumerate(self.bits[2:8]))
            self.pending_write = (addr, sum(b << (15 - k) for k, b in enumerate(self.bits[8:24])))


def chunks(bits: Sequence[int]) -> List[int]:
    """Host commands that clock `bits` out on DI: (n, byte) per 8 bits."""
    out: List[int] = []
    for i in range(0, len(bits), 8):
        c = list(bits[i:i + 8])
        out += [len(c), sum(b << (7 - k) for k, b in enumerate(c))]
    return out


def instr(op: int, addr: int, data: int = None) -> List[int]:
    bits = [1, (op >> 1) & 1, op & 1] + [(addr >> (5 - k)) & 1 for k in range(6)]
    if data is not None:
        bits += [(data >> (15 - k)) & 1 for k in range(16)]
    return bits


@cocotb.test()
async def test_census_microwire(dut):
    """93C46 x16: EWEN, WRITE 0xBEEF to word 5, status poll until the write cycle ends, then
    READ word 5 back (dummy 0, 16 bits). The EEPROM model checks the SK, DI and CS timing."""
    ee = Eeprom93C46()
    ee.mem[6] = 0x1234
    h = await boot(dut, {2: "microwire_host"}, stream=True)
    try:
        def peer(t, uo, uio_out, uio_oe):
            pins = uio_out & uio_oe
            do = ee.step(pins & 1, (pins >> 1) & 1, (pins >> 2) & 1)
            return 0, do << 3

        async def txn(cmds: List[int], cycles: int) -> None:
            await run(h, cycles, peer=peer, pushes=push_schedule(2, cmds, 10, 450), uio_in=ee.do << 3)

        await txn([0x10] + chunks(instr(0, 0b110000)) + [0x00], 4000)
        await txn([0x10] + chunks(instr(1, 5, 0xBEEF)) + [0x00, 0x20], 6000 + 1500 * US)
        await txn([0x10] + chunks(instr(2, 5)) + [0x48, 0x48, 0x00], 5000)
        lo = await h.read_host_tx(2)
        await h.send_cmd(make_host_rx_cmd(2, 0x80))
        await run(h, 200, peer=peer, uio_in=ee.do << 3)
        hi = await h.read_host_tx(2)
        assert ee.log[:2] == ["EWEN", "WRITE 5 beef"] and ee.log[3] == "READ 5", f"EEPROM saw {ee.log}"
        assert ee.log[2].startswith("READY after") and len(ee.log) == 4, f"status poll {ee.log}"
        assert not ee.errors, f"timing errors: {ee.errors[:5]}"
        assert (hi << 8) | lo == 0xBEEF, f"read back 0x{hi:02x}{lo:02x}"
        dut._log.info(f"PASS test_census_microwire: {ee.log}, read 0x{hi:02x}{lo:02x} ({h.cycle} cycles)")
    finally:
        h.close()
