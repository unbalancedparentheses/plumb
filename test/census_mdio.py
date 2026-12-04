"""Census: MDIO station management (`mdio_host.pasm`) against an independent clause 22 PHY."""
from __future__ import annotations

from typing import Dict, List

import cocotb

from census_common import boot, run
from rp2350_loader import make_host_rx_cmd


class Clause22Phy:
    """Independent IEEE 802.3 clause 22 PHY management interface (22.2.4.5, 22.3.4). Samples MDIO
    on MDC rising edges; a frame is >= 32 preamble ones, ST 01, OP (10 read, 01 write), PHYAD,
    REGAD, TA, 16 data bits. On a read addressed to it, it leaves the first TA bit high-Z,
    drives the second 0 and then the data MSB first, each changing `delay` cycles (300 ns, the
    maximum clock-to-output delay) after an MDC rise, and releases after the last bit.
    Checks MDC high and low >= 160 ns, period >= 400 ns, that the STA never changes MDIO in the
    same 20 ns sample as an MDC rise (setup and hold >= 10 ns), that a write's TA is 1 0, and
    that the two sides never drive MDIO at the same time."""

    def __init__(self, addr: int, regs: Dict[int, int], delay: int = 15):
        self.addr, self.regs, self.delay = addr, dict(regs), delay
        self.t = 0
        self.prev_mdc = 0
        self.prev_sta = None
        self.last_rise = self.last_fall = -10**9
        self.ones = 0
        self.state = "PRE"
        self.bits: List[int] = []
        self.drive = None  # level the PHY drives, or None
        self.read, self.pending = False, None
        self.sched: List[tuple] = []
        self.log: List[str] = []
        self.errors: List[str] = []

    def step(self, mdc: int, sta_oe: int, sta_out: int) -> int:
        """One cycle: returns the MDIO level (pull-up when nobody drives)."""
        t = self.t
        while self.sched and self.sched[0][0] <= t:
            self.drive = self.sched.pop(0)[1]
        if sta_oe and self.drive is not None:
            self.errors.append(f"t={t}: MDIO driven by both")
        bus = sta_out if sta_oe else (self.drive if self.drive is not None else 1)
        sta = sta_out if sta_oe else None
        rise = mdc and not self.prev_mdc
        if rise and sta != self.prev_sta:
            self.errors.append(f"t={t}: MDIO changed on the MDC rise")
        if rise:
            if t - self.last_fall < 8:
                self.errors.append(f"t={t}: MDC low {(t - self.last_fall) * 20} ns")
            if t - self.last_rise < 20:
                self.errors.append(f"t={t}: MDC period {(t - self.last_rise) * 20} ns")
            self.last_rise = t
            self._bit(bus)
        if not mdc and self.prev_mdc:
            if t - self.last_rise < 8:
                self.errors.append(f"t={t}: MDC high {(t - self.last_rise) * 20} ns")
            self.last_fall = t
        self.prev_mdc, self.prev_sta = mdc, sta
        self.t += 1
        return bus

    def _bit(self, b: int) -> None:
        t = self.t
        if self.state == "PRE":
            if b:
                self.ones += 1
            elif self.ones >= 32:
                self.state, self.bits = "HDR", [0]
            else:
                self.ones = 0
            return
        self.bits.append(b)
        n = len(self.bits)
        if n == 14:
            st, op = self.bits[0:2], self.bits[2:4]
            self.phy = sum(x << (4 - k) for k, x in enumerate(self.bits[4:9]))
            self.reg = sum(x << (4 - k) for k, x in enumerate(self.bits[9:14]))
            assert st == [0, 1], f"MDIO ST {st}"
            self.read = op == [1, 0]
            if self.read and self.phy == self.addr:
                v = self.regs.get(self.reg, 0)
                # this rise sampled REGAD0; TA1 is sampled on the next, TA2 (our 0) on the one after
                self.pending = [0] + [(v >> (15 - k)) & 1 for k in range(16)] + [None]
            else:
                self.pending = None
        if self.read and self.pending is not None and n >= 15:
            self.sched.append((t + self.delay, self.pending.pop(0)))
            if not self.pending:
                self.pending = None
        if not self.read and n == 16 and self.bits[14:16] != [1, 0]:
            self.errors.append(f"write TA {self.bits[14:16]}")
        if n == 32:
            data = sum(x << (15 - k) for k, x in enumerate(self.bits[16:32]))
            if self.read:
                self.log.append(f"READ {self.phy}.{self.reg} {data:04x}")
            else:
                self.log.append(f"WRITE {self.phy}.{self.reg} {data:04x}")
                if self.phy == self.addr:
                    self.regs[self.reg] = data
            self.state, self.ones = "PRE", 0


def frame(op: int, phy: int, reg: int, data: int = None) -> List[int]:
    w = (0b01 << 14) | (op << 12) | (phy << 7) | (reg << 2) | 0b10
    out = [w >> 8, w & 0xFF]
    if data is not None:
        out += [data >> 8, data & 0xFF]
    return out


@cocotb.test()
async def test_census_mdio(dut):
    """Clause 22: write 0xBEEF to PHY 1 register 4, read it back, read register 2 (PHY ID 1,
    0x0141)."""
    phy = Clause22Phy(1, {2: 0x0141, 4: 0x01E1})
    h = await boot(dut, {2: "mdio_host"})
    bus = 1
    try:
        def peer(t, uo, uio_out, uio_oe):
            nonlocal bus
            bus = phy.step((uio_out >> 1) & 1, uio_oe & 1, uio_out & 1)
            return 0, bus

        async def send(data: List[int], cycles: int) -> None:
            for b in data:
                await h.send_cmd(make_host_rx_cmd(2, b))
            await run(h, cycles, peer=peer, uio_in=bus)

        async def read16() -> int:
            hi = await h.read_host_tx(2)
            await h.send_cmd(make_host_rx_cmd(2, 0))
            await run(h, 20, peer=peer, uio_in=bus)
            return (hi << 8) | await h.read_host_tx(2)

        await send(frame(0b01, 1, 4, 0xBEEF), 1600)
        got = []
        for p, r in ((1, 4), (1, 2)):
            await send(frame(0b10, p, r), 1600)
            got.append(await read16())
        assert phy.log == ["WRITE 1.4 beef", "READ 1.4 beef", "READ 1.2 0141"], phy.log
        assert got == [0xBEEF, 0x0141], [hex(g) for g in got]
        assert not phy.errors, phy.errors[:5]
        dut._log.info(f"PASS test_census_mdio: {phy.log} ({h.cycle} cycles)")
    finally:
        h.close()
