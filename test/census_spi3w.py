"""Census: 3-wire SPI master (`spi3w_master.pasm`) against an independent BMP280-style device."""
from __future__ import annotations

from typing import Dict, List

import cocotb

from census_common import boot, push_schedule, run


class Spi3WireDevice:
    """Independent 3-wire SPI slave in the style of the Bosch BMP280 (datasheet 5.3, spi3w_en=1):
    mode 3 (SCK high when CSB falls), data sampled on SCK rising edges MSB first. The first
    byte is RW (bit 7, 1 = read) + 7-bit register address; a write is pairs of control byte
    and data byte; a read drives SDIO from the first SCK falling edge after the
    address byte, `tpd` cycles (40 ns; datasheet <= 30 ns) after each fall, auto-incrementing,
    until CSB rises. Checks: SCK cycle >= 100 ns (<= 10 MHz), high and low >= 20 ns, SDI never
    changing in the sample of a rising edge (setup and hold >= 20 ns), CSB setup >= 20 ns
    before the first rise, and that master and device never drive SDIO together."""

    def __init__(self, regs: Dict[int, int], tpd: int = 2):
        self.regs, self.tpd = dict(regs), tpd
        self.t = 0
        self.prev = (1, 1, 0, 0)
        self.drive = None
        self.sched: List[tuple] = []
        self.bits = 0
        self.byte = 0
        self.nbytes = 0
        self.addr = None
        self.read = False
        self.last_rise = self.last_fall = self.cs_fall = -10**9
        self.log: List[str] = []
        self.errors: List[str] = []

    def step(self, cs: int, sck: int, m_oe: int, m_out: int) -> int:
        t = self.t
        while self.sched and self.sched[0][0] <= t:
            self.drive = self.sched.pop(0)[1]
        if cs:
            self.drive = None
            self.sched = []
        if m_oe and self.drive is not None:
            self.errors.append(f"t={t}: SDIO driven by both")
        sdio = m_out if m_oe else (self.drive if self.drive is not None else 1)
        pcs, psck, poe, pout = self.prev
        if not cs and pcs:
            if not sck:
                self.errors.append("SCK low when CSB fell (not mode 3)")
            self.cs_fall, self.bits, self.byte, self.nbytes, self.addr = t, 0, 0, 0, None
        if not cs and sck and not psck:
            if t - self.last_rise < 5:
                self.errors.append(f"t={t}: SCK cycle {(t - self.last_rise) * 20} ns")
            if t - self.last_fall < 1 or t - self.cs_fall < 1:
                self.errors.append(f"t={t}: SCK low / CSB setup < 20 ns")
            if m_oe and (m_oe, m_out) != (poe, pout):
                self.errors.append(f"t={t}: SDI changed on the SCK rise")
            self.last_rise = t
            self._bit(sdio)
        if not cs and psck and not sck:
            if t - self.last_rise < 1:
                self.errors.append(f"t={t}: SCK high < 20 ns")
            self.last_fall = t
            if self.read and self.addr is not None:
                v = self.regs.get(self.addr, 0)
                self.sched.append((t + self.tpd, (v >> (7 - self.bits)) & 1))
        self.prev = (cs, sck, m_oe, m_out)
        self.t += 1
        return sdio

    def _bit(self, b: int) -> None:
        self.byte = (self.byte << 1) | b
        self.bits += 1
        if self.bits < 8:
            return
        v, self.bits, self.byte = self.byte, 0, 0
        if self.addr is None:
            self.read, self.addr = bool(v & 0x80), v & 0x7F
            self.log.append(f"{'R' if self.read else 'W'} {self.addr:02x}")
            return
        if self.read:
            self.log.append(f"  -> {self.regs.get(self.addr, 0):02x}")
        else:  # a write is control byte / data byte pairs
            self.regs[self.addr] = v
            self.log.append(f"  <- {v:02x}")
            self.addr = None
            return
        self.addr = (self.addr + 1) & 0x7F


@cocotb.test()
async def test_census_spi3w(dut):
    """Read the chip ID (0xD0 = 0x58), write ctrl_meas and config (0x74 = 0x27, 0x75 = 0xA0)
    in one burst, then read both back in a 2-byte read."""
    dev = Spi3WireDevice({0x50: 0x58, 0x74: 0x00, 0x75: 0x00})
    h = await boot(dut, {2: "spi3w_master"}, stream=True)
    sdio = 1
    try:
        def peer(t, uo, uio_out, uio_oe):
            nonlocal sdio
            if uio_oe & 3 == 3:
                sdio = dev.step(uio_out & 1, (uio_out >> 1) & 1, (uio_oe >> 2) & 1, (uio_out >> 2) & 1)
            return 0, sdio << 2

        async def txn(data: List[int]) -> None:
            await run(h, 100 * len(data) + 400, peer=peer, pushes=push_schedule(2, data, 10, 100), uio_in=sdio << 2)

        await txn([0x81, 0x80 | 0x50])
        chip_id = await h.read_host_tx(2)
        await txn([3, 0x74, 0x27, 0x75, 0xA0])
        await txn([0x82, 0x80 | 0x74])
        second = await h.read_host_tx(2)
        await txn([0x40])
        first = await h.read_host_tx(2)
        assert chip_id == 0x58, f"chip id 0x{chip_id:02x}"
        assert (first, second) == (0x27, 0xA0), f"read back {first:02x} {second:02x}"
        assert dev.log == ["R 50", "  -> 58", "W 74", "  <- 27", "W 75", "  <- a0", "R 74", "  -> 27", "  -> a0"], dev.log
        assert not dev.errors, dev.errors[:5]
        dut._log.info(f"PASS test_census_spi3w: {dev.log} ({h.cycle} cycles)")
    finally:
        h.close()
