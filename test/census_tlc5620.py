"""Census: TLC5620 DAC writer (`tlc5620_dac.pasm`) against an independent TLC5620 model."""
from __future__ import annotations

from typing import Dict, List

import cocotb

from census_common import boot, push_schedule, run


class Tlc5620:
    """Independent TI TLC5620 serial interface (datasheet SLAS081): with LOAD high, DATA is
    shifted in on each CLK falling edge; a LOAD falling edge takes the last 11 bits
    (A1 A0 RNG D7..D0) into the selected DAC's input latch, and updates its output at once if
    LDAC is low; an LDAC falling edge updates all four outputs. Checks the datasheet limits:
    fCLK <= 1 MHz, CLK high and low >= 50 ns, DATA setup and hold >= 50 ns around the CLK
    fall, LOAD falls >= 50 ns after the last CLK fall, LOAD and LDAC pulses >= 250 ns."""

    def __init__(self):
        self.t = 0
        self.prev = (0, 0, 1, 1)
        self.bits: List[int] = []
        self.latch: Dict[int, tuple] = {}
        self.out: Dict[int, tuple] = {}
        self.updates: List[Dict[int, tuple]] = []
        self.last = {"clk_r": -10**9, "clk_f": -10**9, "data": -10**9, "load_f": -10**9, "ldac_f": -10**9}
        self.errors: List[str] = []

    def step(self, clk: int, data: int, load: int, ldac: int) -> None:
        t, L = self.t, self.last
        pc, pd, pl, pa = self.prev
        if data != pd:
            if t - L["clk_f"] < 3:
                self.errors.append(f"t={t}: DATA hold {(t - L['clk_f']) * 20} ns")
            L["data"] = t
        if clk and not pc:
            if t - L["clk_f"] < 3:
                self.errors.append(f"t={t}: CLK low {(t - L['clk_f']) * 20} ns")
            if t - L["clk_r"] < 50:
                self.errors.append(f"t={t}: CLK period {(t - L['clk_r']) * 20} ns > 1 MHz")
            L["clk_r"] = t
        if pc and not clk:
            if t - L["clk_r"] < 3:
                self.errors.append(f"t={t}: CLK high {(t - L['clk_r']) * 20} ns")
            if t - L["data"] < 3:
                self.errors.append(f"t={t}: DATA setup {(t - L['data']) * 20} ns")
            L["clk_f"] = t
            if load:
                self.bits.append(data)
        if pl and not load:
            if t - L["clk_f"] < 3:
                self.errors.append(f"t={t}: LOAD {(t - L['clk_f']) * 20} ns after CLK")
            L["load_f"] = t
            b = self.bits[-11:]
            assert len(b) == 11, f"LOAD after {len(self.bits)} bits"
            dac = b[0] * 2 + b[1]
            self.latch[dac] = (b[2], sum(x << (7 - k) for k, x in enumerate(b[3:])))
            self.bits = []
            if not ldac:
                self.out[dac] = self.latch[dac]
        if load and not pl and t - L["load_f"] < 13:
            self.errors.append(f"t={t}: LOAD pulse {(t - L['load_f']) * 20} ns")
        if pa and not ldac:
            L["ldac_f"] = t
            self.out.update(self.latch)
            self.updates.append(dict(self.out))
        if ldac and not pa and t - L["ldac_f"] < 13:
            self.errors.append(f"t={t}: LDAC pulse {(t - L['ldac_f']) * 20} ns")
        self.prev = (clk, data, load, ldac)
        self.t += 1


@cocotb.test()
async def test_census_tlc5620(dut):
    """Write all four DACs (A = 0x80 x1, B = 0x40 x2, C = 0xFF x1, D = 0x01 x2) with LDAC held
    high, check no output changed, then pulse LDAC and check all four update together."""
    words = [(0, 0, 0x80), (1, 1, 0x40), (2, 0, 0xFF), (3, 1, 0x01)]
    dac = Tlc5620()
    h = await boot(dut, {2: "tlc5620_dac"}, stream=True)
    try:
        pushes: Dict[int, int] = {}
        for i, (a, rng, code) in enumerate(words):
            pushes.update(push_schedule(2, [(a << 6) | (rng << 5), code], 10 + 1000 * i, 100))
        pushes.update(push_schedule(2, [0x01], 4200, 100))

        def peer(t, uo, uio_out, uio_oe):
            if uio_oe & 0xF != 0xF:  # not driving yet
                return 0, 0
            v = uio_out
            dac.step(v & 1, (v >> 1) & 1, (v >> 2) & 1, (v >> 3) & 1)
            return 0, 0

        await run(h, 4100, peer=peer, pushes=pushes)
        assert dac.out == {} and len(dac.latch) == 4, f"outputs changed before LDAC: {dac.out}"
        await run(h, 400, peer=peer, pushes={t - 4100: v for t, v in pushes.items() if t >= 4100})
        want = {a: (rng, code) for a, rng, code in words}
        assert dac.updates == [want], f"DAC updates {dac.updates}"
        assert not dac.errors, dac.errors[:5]
        dut._log.info(f"PASS test_census_tlc5620: {dac.updates} ({h.cycle} cycles)")
    finally:
        h.close()
