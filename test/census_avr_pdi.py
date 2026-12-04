"""Census: AVR PDI programmer (`avr_pdi.pasm`) against an independent ATxmega PDI device model."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import boot, push_schedule, run


class PdiDevice:
    """Independent PDI device (ATxmega manual, "Program and Debug Interface"). It samples
    PDI_DATA on PDI_CLK rising edges; a frame is start 0, 8 data LSB first, even parity, 2 stop
    1. It needs 16 or more clock cycles with PDI_DATA high before the first frame (PDI enable).
    STCS (0xC0 | a) writes the next byte into control/status register a; LDCS (0x80 | a) makes
    the device answer with register a after its guard time (CTRL.GTVAL: 0 = 128 idle bits ...
    3 = 16, 7 = 2), driving PDI_DATA from each falling edge. Registers: 0 STATUS, 1 RESET (writing
    0x59 holds the core in reset and reads back 0x01), 2 CTRL."""

    GUARD = {0: 128, 1: 64, 2: 32, 3: 16, 4: 8, 5: 4, 6: 2, 7: 2}

    def __init__(self):
        self.regs = {0: 0x00, 1: 0x00, 2: 0x00}
        self.prev_clk = 1
        self.idle_high = 0
        self.enabled = False
        self.rx_bits: List[int] = []
        self.pending_stcs = None
        self.tx_bits: List[int] = []
        self.guard_left = 0
        self.drive = None  # level the device drives, or None
        self.got: List[int] = []  # frames received
        self.parity_errors = 0
        self.rises: List[int] = []
        self.t = 0

    def step(self, clk: int, bus: int) -> None:
        rise = self.prev_clk == 0 and clk == 1
        fall = self.prev_clk == 1 and clk == 0
        if rise:
            self.rises.append(self.t)
            if not self.enabled:
                self.idle_high = self.idle_high + 1 if bus else 0
                self.enabled = self.idle_high >= 16
            elif self.tx_bits or self.guard_left:
                pass  # sending: the device does not listen
            elif self.rx_bits or bus == 0:
                self.rx_bits.append(bus)
                if len(self.rx_bits) == 12:
                    self.frame(self.rx_bits)
                    self.rx_bits = []
        if fall and (self.guard_left or self.tx_bits):
            if self.guard_left:
                self.guard_left -= 1
                self.drive = 1
            else:
                self.drive = self.tx_bits.pop(0)
        elif fall:
            self.drive = None
        self.prev_clk = clk
        self.t += 1

    def frame(self, bits: List[int]) -> None:
        assert bits[0] == 0 and bits[10] == 1 and bits[11] == 1, f"PDI framing error {bits}"
        v = sum(b << k for k, b in enumerate(bits[1:9]))
        if (sum(bits[1:9]) + bits[9]) % 2:
            self.parity_errors += 1
        self.got.append(v)
        if self.pending_stcs is not None:
            a = self.pending_stcs
            self.regs[a] = (0x01 if v == 0x59 else 0x00) if a == 1 else v
            self.pending_stcs = None
        elif v & 0xF0 == 0xC0:
            self.pending_stcs = v & 0x0F
        elif v & 0xF0 == 0x80:
            r = self.regs.get(v & 0x0F, 0)
            data = [(r >> k) & 1 for k in range(8)]
            self.tx_bits = [0] + data + [sum(data) % 2, 1, 1]
            self.guard_left = self.GUARD[self.regs[2] & 7]


@cocotb.test()
async def test_census_avr_pdi(dut):
    """PDI: after the enable sequence, STCS CTRL = 0x03 (guard time 16 bits), STCS RESET = 0x59,
    LDCS RESET (reads 0x01), LDCS CTRL (reads 0x03). Checks the device received every frame with
    good parity and framing, the bytes the firmware read back, no contention on PDI_DATA, and
    PDI_CLK between 0.1 and 10 MHz with each phase >= 50 ns."""
    seq = [0xC2, 0x03, 0xC1, 0x59, 0x81, 0x82]
    dev = PdiDevice()
    h = await boot(dut, {2: "avr_pdi"}, stream=True)
    reads: List[int] = []
    clk_lows: List[int] = []
    try:
        st = {"low_since": None}

        def peer(t, uo, uio_out, uio_oe):
            clk = (uio_out >> 1) & 1
            chip = (uio_out & 1) if uio_oe & 1 else None
            assert not (chip is not None and dev.drive is not None), f"PDI_DATA contention at {t}"
            bus = chip if chip is not None else (dev.drive if dev.drive is not None else 1)
            dev.step(clk, bus)
            if clk == 0 and st["low_since"] is None:
                st["low_since"] = t
            if clk == 1 and st["low_since"] is not None:
                clk_lows.append(t - st["low_since"])
                st["low_since"] = None
            return 0, bus

        # LDCS RESET goes out last in the first run; its answer comes after 16 guard bits
        await run(h, 8_000, peer=peer, pushes=push_schedule(2, seq[:5], 2_000, 700))
        reads.append(await h.read_host_tx(2))  # readback pauses the lanes (and PDI_CLK)
        await run(h, 3_000, peer=peer, pushes=push_schedule(2, seq[5:], 100, 700))
        reads.append(await h.read_host_tx(2))
        assert dev.enabled, "PDI never enabled (16 idle clocks with PDI_DATA high)"
        assert dev.got == seq, f"device received {[hex(v) for v in dev.got]}"
        assert dev.parity_errors == 0, "parity errors"
        assert reads == [0x01, 0x03], f"firmware read {[hex(v) for v in reads]}"
        per = [b - a for a, b in zip(dev.rises, dev.rises[1:])]
        assert 5 <= min(per) and max(per) <= 500, f"PDI_CLK periods {min(per)}..{max(per)} cycles"
        assert min(clk_lows) >= 3, f"PDI_CLK low {min(clk_lows)} cycles"
        dut._log.info(f"PASS test_census_avr_pdi: device got {[hex(v) for v in dev.got]}, read {[hex(v) for v in reads]}, "
                      f"PDI_CLK period {min(per)}..{max(per)} cycles")
    finally:
        h.close()
