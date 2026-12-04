"""Census: JTAG host (`jtag_host.pasm`) against an independent IEEE 1149.1 TAP model."""
from __future__ import annotations

from typing import Dict, List

import cocotb

from census_common import boot, push_schedule, run

# IEEE 1149.1 TAP controller: state -> (next on TMS=0, next on TMS=1)
TAP = {
    "TLR": ("RTI", "TLR"), "RTI": ("RTI", "SELDR"),
    "SELDR": ("CAPDR", "SELIR"), "CAPDR": ("SHDR", "EX1DR"), "SHDR": ("SHDR", "EX1DR"),
    "EX1DR": ("PDR", "UPDR"), "PDR": ("PDR", "EX2DR"), "EX2DR": ("SHDR", "UPDR"), "UPDR": ("RTI", "SELDR"),
    "SELIR": ("CAPIR", "TLR"), "CAPIR": ("SHIR", "EX1IR"), "SHIR": ("SHIR", "EX1IR"),
    "EX1IR": ("PIR", "UPIR"), "PIR": ("PIR", "EX2IR"), "EX2IR": ("SHIR", "UPIR"), "UPIR": ("RTI", "SELDR"),
}


class TapModel:
    """Independent IEEE 1149.1 TAP with a 4-bit IR (capture value 0001, IDCODE = 1110 selected
    on Test-Logic-Reset, BYPASS = 1111) and a 32-bit IDCODE register. TMS/TDI are sampled and
    the state advances on TCK rising edges; TDO changes on falling edges (1 cycle later) and is
    high-Z (pulled up) outside Shift-IR/Shift-DR. Checks TMS/TDI never change in the sample of a
    TCK rise (setup/hold) and TCK high and low >= 40 ns."""

    def __init__(self, idcode: int):
        self.idcode = idcode
        self.state = "TLR"
        self.ir = 0b1110
        self.sr = 0
        self.srlen = 0
        self.tdo = 1
        self.prev = (1, 0, 0)
        self.t = 0
        self.last_rise = self.last_fall = -10**9
        self.visited: List[str] = []
        self.updates: List[str] = []
        self.errors: List[str] = []

    def step(self, tck: int, tms: int, tdi: int) -> int:
        t = self.t
        ptck, ptms, ptdi = self.prev
        if tck and not ptck:
            if (tms, tdi) != (ptms, ptdi):
                self.errors.append(f"t={t}: TMS/TDI changed on the TCK rise")
            if t - self.last_fall < 2:
                self.errors.append(f"t={t}: TCK low {(t - self.last_fall) * 20} ns")
            self.last_rise = t
            self._rise(tms, tdi)
        if ptck and not tck:
            if t - self.last_rise < 2:
                self.errors.append(f"t={t}: TCK high {(t - self.last_rise) * 20} ns")
            self.last_fall = t
            self.tdo = (self.sr & 1) if self.state in ("SHIR", "SHDR") else 1
        self.prev = (tck, tms, tdi)
        self.t += 1
        return self.tdo

    def _rise(self, tms: int, tdi: int) -> None:
        s = self.state
        if s in ("SHIR", "SHDR"):
            self.sr = (self.sr >> 1) | (tdi << (self.srlen - 1))
        nxt = TAP[s][tms]
        if nxt == "CAPIR":
            self.sr, self.srlen = 0b0001, 4
        elif nxt == "CAPDR":
            if self.ir == 0b1110:
                self.sr, self.srlen = self.idcode, 32
            else:
                self.sr, self.srlen = 0, 1
        elif nxt == "UPIR":
            self.ir = self.sr & 0xF
            self.updates.append(f"IR {self.ir:04b}")
        elif nxt == "UPDR":
            self.updates.append(f"DR {self.srlen}")
        elif nxt == "TLR":
            self.ir = 0b1110
        if nxt != s:
            self.visited.append(nxt)
        self.state = nxt


@cocotb.test()
async def test_census_jtag(dut):
    """Reset the TAP (5 x TMS=1, then Run-Test/Idle), shift IR = IDCODE (1110) while reading the
    IR capture (xx01), then read the 32-bit IDCODE 8 bits per DR scan (skipping 0, 8, 16, 24
    bits), each scan from Run-Test/Idle back to Run-Test/Idle."""
    idcode = 0x4BA00477
    tap = TapModel(idcode)
    h = await boot(dut, {2: "jtag_host"}, stream=True)
    tdo = 1
    try:
        def peer(t, uo, uio_out, uio_oe):
            nonlocal tdo
            if uio_oe & 7 == 7:
                tdo = tap.step(uio_out & 1, (uio_out >> 1) & 1, (uio_out >> 2) & 1)
            return 0, tdo << 3

        to_idle = [0x82, 0b01]  # Exit1 -> Update -> Run-Test/Idle
        seq = [0x86, 0b011111] + [0x84, 0b0011] + [4, 0, 0b1110] + to_idle
        await run(h, 200 * len(seq) + 400, peer=peer, pushes=push_schedule(2, seq, 10, 200), uio_in=tdo << 3)
        ir_cap = (await h.read_host_tx(2)) >> 4
        assert tap.state == "RTI" and tap.updates == ["IR 1110"], (tap.state, tap.updates)
        got = 0
        for k in range(4):
            seq = [0x83, 0b001, 8, 8 * k, 0xFF] + to_idle
            await run(h, 200 * len(seq) + 600, peer=peer, pushes=push_schedule(2, seq, 10, 200), uio_in=tdo << 3)
            got |= (await h.read_host_tx(2)) << (8 * k)
            assert tap.state == "RTI", tap.state
        assert ir_cap & 0b11 == 0b01, f"IR capture {ir_cap:04b}"
        assert got == idcode, f"IDCODE 0x{got:08x}"
        assert tap.updates == ["IR 1110"] + ["DR 32"] * 4, tap.updates
        assert not tap.errors, tap.errors[:5]
        dut._log.info(f"PASS test_census_jtag: IR capture {ir_cap:04b}, IDCODE 0x{got:08x} ({h.cycle} cycles)")
    finally:
        h.close()
