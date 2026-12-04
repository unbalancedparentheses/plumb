"""Census: cJTAG (IEEE 1149.7) OScan1 host (`cjtag_oscan1.pasm`) against an independent TAP.7
target model: escape detection, online activation, OScan1 packets with TDO turnaround."""
from __future__ import annotations

from typing import List, Optional

import cocotb

from census_common import boot, push_schedule, run

TAP = {
    "TLR": ("RTI", "TLR"), "RTI": ("RTI", "SELDR"),
    "SELDR": ("CAPDR", "SELIR"), "CAPDR": ("SHDR", "EX1DR"), "SHDR": ("SHDR", "EX1DR"),
    "EX1DR": ("PDR", "UPDR"), "PDR": ("PDR", "EX2DR"), "EX2DR": ("SHDR", "UPDR"), "UPDR": ("RTI", "SELDR"),
    "SELIR": ("CAPIR", "TLR"), "CAPIR": ("SHIR", "EX1IR"), "SHIR": ("SHIR", "EX1IR"),
    "EX1IR": ("PIR", "UPIR"), "PIR": ("PIR", "EX2IR"), "EX2IR": ("SHIR", "UPIR"), "UPIR": ("RTI", "SELDR"),
}
# Online activation code as sent (OAC, EC, CP, 4 bits each); values from memory of 1149.7,
# matched to what sigrok's cjtag decoder expects (12-bit form: the 8th bit is 1).
OAC = [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0]
IDCODE = 0x1E5A1B37


class Tap7Target:
    """TAP.7 target on TCKC/TMSC. Samples TMSC on TCKC rises. Counts TMSC edges while TCKC is
    high: at the fall, 6..7 edges are a selection escape (an online activation code of 12 bits
    follows, sampled on the next rises; a correct code enters OScan1), >= 8 a reset escape.
    Before activation it is a 4-wire-compatible TAP (TMSC = TMS on each rise). In OScan1 each TCK
    is 3 TCKC periods: nTDI, TMS (both sampled on the rise), TDO: the target drives TMSC from the
    fall that starts the TDO period to the fall that ends it, and the TAP advances on its rise.
    The TMSC line is the host's level when it drives, else the target's, else the keeper (the
    last level). Checks: no contention, TMSC stable on every rise, TCKC high/low >= 100 ns."""

    def __init__(self):
        self.mode = "std"
        self.state = "TLR"
        self.sr = 0
        self.oac: List[int] = []
        self.slot = 0
        self.tdi = self.tms = 0
        self.drive: Optional[int] = None
        self.line = 0
        self.prev_ck = 0
        self.prev_line = 0
        self.esc = 0
        self.escapes: List[int] = []
        self.tdo_bits: List[int] = []
        self.visited: List[str] = []
        self.errors: List[str] = []
        self.t = 0
        self.last_edge = -10**9

    def _tap(self, tms: int, tdi: int) -> None:
        s = self.state
        if s == "SHDR":
            self.tdo_bits.append(self.sr & 1)
            self.sr = (self.sr >> 1) | (tdi << 31)
        nxt = TAP[s][tms]
        if nxt == "CAPDR":
            self.sr = IDCODE  # IDCODE is the only data register used here
        if nxt != s:
            self.visited.append(nxt)
        self.state = nxt

    def __call__(self, t: int, uo: int, uio_out: int, uio_oe: int):
        ck, host_oe, host_v = uio_out & 1, (uio_oe >> 1) & 1, (uio_out >> 1) & 1
        if host_oe and self.drive is not None:
            self.errors.append(f"t={self.t}: TMSC contention")
        line = host_v if host_oe else self.drive if self.drive is not None else self.line
        self.line = line
        if ck != self.prev_ck:
            if self.t - self.last_edge < 5:
                self.errors.append(f"t={self.t}: TCKC {'low' if ck else 'high'} {(self.t - self.last_edge) * 20} ns")
            self.last_edge = self.t
        if ck and not self.prev_ck:  # rise
            if line != self.prev_line:
                self.errors.append(f"t={self.t}: TMSC changed on the TCKC rise")
            if self.mode == "std":
                self._tap(line, 1)
            elif self.mode == "oac":
                self.oac.append(line)
                if len(self.oac) == 12:
                    if self.oac != OAC:
                        self.errors.append(f"activation code {self.oac}")
                    self.mode, self.slot = "oscan1", 0
            else:
                if self.slot == 0:
                    self.tdi = 1 - line
                elif self.slot == 1:
                    self.tms = line
                else:
                    if host_oe:
                        self.errors.append(f"t={self.t}: host drives TMSC in the TDO period")
                    self._tap(self.tms, self.tdi)
                self.slot = (self.slot + 1) % 3
        elif ck and line != self.prev_line:
            self.esc += 1
        if self.prev_ck and not ck:  # fall
            if self.esc:
                self.escapes.append(self.esc)
                if 6 <= self.esc <= 7:
                    self.mode, self.oac = "oac", []
                elif self.esc >= 8:
                    self.mode, self.state = "std", "TLR"
                self.esc = 0
            if self.mode == "oscan1":
                self.drive = ((self.sr & 1) if self.state == "SHDR" else 1) if self.slot == 2 else None
        self.prev_ck, self.prev_line = ck, line
        self.t += 1
        return 0, ck | (line << 1)


@cocotb.test()
async def test_census_cjtag(dut):
    """Reset walk in 4-wire-compatible mode, selection escape (6 edges), 12-bit activation code
    into OScan1, then IDCODE read in OScan1: to Shift-DR, 4 x 8 packets, Update-DR, Run-Test/Idle.
    TCKC 5 MHz, so 1.67 MHz TCK in OScan1 (3 TCKC per TCK)."""
    h = await boot(dut, {2: "cjtag_oscan1"}, stream=True)
    tgt = Tap7Target()
    try:
        pre = [0x85, 0x1F, 0x46, 0x8C, 0x8C, 5, 0b00101, 0xFF]
        await run(h, 200 * len(pre) + 600, peer=tgt, pushes=push_schedule(2, pre, 10, 200))
        await h.read_host_tx(2)
        assert tgt.mode == "oscan1" and tgt.state == "SHDR", f"{tgt.mode} {tgt.state} {tgt.errors}"
        got = 0
        for k, s in enumerate([0, 0, 0, 0x80]):
            await run(h, 1000, peer=tgt, pushes=push_schedule(2, [8, s, 0xFF], 10, 200))
            got |= (await h.read_host_tx(2)) << (8 * k)
        await run(h, 800, peer=tgt, pushes=push_schedule(2, [2, 0b01, 0xFF], 10, 200))
        assert not tgt.errors, tgt.errors[:5]
        assert tgt.escapes == [6], tgt.escapes
        assert got == IDCODE, f"IDCODE 0x{got:08x}"
        assert sum(tgt.tdo_bits[k] << k for k in range(32)) == IDCODE
        assert tgt.state == "RTI" and "UPDR" in tgt.visited, f"{tgt.state} {tgt.visited}"
        dut._log.info(f"PASS test_census_cjtag: IDCODE 0x{got:08x} in OScan1, escapes {tgt.escapes}")
    finally:
        h.close()
