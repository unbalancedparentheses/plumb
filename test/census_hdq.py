"""Census: TI HDQ host (`hdq_master.pasm`) against an independent bq27xxx-like HDQ device."""
from __future__ import annotations

from typing import Dict, List, Optional

import cocotb

from census_common import US, boot, run
from rp2350_loader import make_host_rx_cmd


class HdqDevice:
    """Independent HDQ slave with the TI bq27 timing table: a low of >= 190 us is a break
    (tB); the host's bits are told apart by their low time, 0.5..50 us = 1 (tHW1) and
    86..145 us = 0 (tHW0), with a bit cycle >= 190 us (tCYCH) and a break recovery >= 40 us
    (tBR). The first byte, LSB first, is the address with R/W in bit 7. For a read the device
    answers 300 us after the falling edge of the last address bit (tRSPS 190..950 us) with 8 bits
    LSB first: 205 us cycles (tCYCD), low 40 us for a 1 (tDW1) and 110 us for a 0 (tDW0). It
    records any timing violation, including a host break sooner than tTRND = 250 us after the
    end of its last bit cycle."""

    def __init__(self, regs: Dict[int, int]):
        self.regs = dict(regs)
        self.t = 0
        self.prev = 1
        self.fall = 0
        self.rise = 0
        self.bits: List[int] = []
        self.cmd: Optional[int] = None
        self.drive: List[tuple] = []
        self.bit_falls: List[int] = []
        self.answer_end = -1
        self.errors: List[str] = []
        self.log: List[str] = []
        self.breaks: List[float] = []
        self.lows: List[float] = []

    def _start_answer(self, t0: int, value: int) -> None:
        s = t0
        for k in range(8):
            b = (value >> k) & 1
            self.drive.append((s, s + (40 if b else 110) * US))
            s += 205 * US
        self.answer_end = s

    def step(self, host_low: bool) -> int:
        t = self.t
        dev_low = any(a <= t < b for a, b in self.drive)
        if host_low and t < self.answer_end:
            self.errors.append(f"host drove HDQ during the device's answer at {t}")
        bus = 0 if (host_low or dev_low) else 1
        if self.prev == 1 and bus == 0 and not dev_low:
            self.fall = t
            if self.answer_end >= 0 and t < self.answer_end + 250 * US and t >= self.answer_end - 1:
                self.errors.append(f"turnaround {(t - self.answer_end) / US} us < 250 us")
        if self.prev == 0 and bus == 1 and not any(a < t <= b for a, b in self.drive):
            low = (t - self.fall) / US
            if low >= 190:
                self.breaks.append(low)
                self.bits, self.cmd, self.bit_falls = [], None, []
                self.brk_end = t
            else:
                if not self.bit_falls:
                    rec = (self.fall - self.brk_end) / US
                    if rec < 40:
                        self.errors.append(f"break recovery {rec} us")
                elif (self.fall - self.bit_falls[-1]) / US < 190:
                    self.errors.append(f"host bit cycle {(self.fall - self.bit_falls[-1]) / US} us")
                self.bit_falls.append(self.fall)
                self.lows.append(low)
                if low <= 50 and low >= 0.5:
                    self.bits.append(1)
                elif 86 <= low <= 145:
                    self.bits.append(0)
                else:
                    self.errors.append(f"host bit low {low} us")
                    self.bits.append(0)
                if len(self.bits) == 8 and self.cmd is None:
                    self.cmd = sum(b << k for k, b in enumerate(self.bits))
                    self.bits = []
                    if not self.cmd & 0x80:
                        v = self.regs.get(self.cmd, 0)
                        self.log.append(f"R {self.cmd:#04x} -> {v:#04x}")
                        self._start_answer(self.fall + 300 * US, v)
                elif len(self.bits) == 8:
                    v = sum(b << k for k, b in enumerate(self.bits))
                    self.regs[self.cmd & 0x7F] = v
                    self.log.append(f"W {self.cmd & 0x7F:#04x} <- {v:#04x}")
                    self.bits = []
        self.prev = bus
        self.t += 1
        return bus


@cocotb.test()
async def test_census_hdq(dut):
    """Write register 0x05 = 0x3C, read it back, then read register 0x00 (0x5A; address 0 is
    the case a read must not mistake for a finished write). Checks the device's view of every
    break, bit low time and cycle against the bq27 HDQ table and the values read."""
    h = await boot(dut, {2: "hdq_master"})
    try:
        dev = HdqDevice({0x00: 0x5A, 0x05: 0x11})

        def peer(t, uo, uio_out, uio_oe):
            assert (uio_out & 1) == 0, "HDQ pad driven high"
            return 0, 0xFE | dev.step(bool(uio_oe & 1))

        for b in (0x85, 0x3C):
            await h.send_cmd(make_host_rx_cmd(2, b))
        await run(h, 10_042 + 2_514 + 16 * 10_000 + 23_000, peer=peer, uio_in=0xFF)
        reads = []
        for reg in (0x05, 0x00):
            await h.send_cmd(make_host_rx_cmd(2, reg))
            await run(h, 10_042 + 2_514 + 8 * 10_000 + 15_000 + 8 * 10_250 + 23_000, peer=peer, uio_in=0xFF)
            reads.append(await h.read_host_tx(2))
        assert dev.log == ["W 0x05 <- 0x3c", "R 0x05 -> 0x3c", "R 0x00 -> 0x5a"], f"device log {dev.log}"
        assert reads == [0x3C, 0x5A], f"host read {[hex(x) for x in reads]}"
        assert not dev.errors, f"timing violations: {dev.errors}"
        assert all(b >= 190 for b in dev.breaks), f"breaks {dev.breaks} us"
        dut._log.info(f"PASS test_census_hdq: {dev.log}, breaks {set(dev.breaks)} us, host lows {sorted(set(dev.lows))} us")
    finally:
        h.close()
