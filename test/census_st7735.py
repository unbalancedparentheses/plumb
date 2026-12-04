"""Census: ST7735 writer (`st7735_lcd.pasm`) against an independent ST7735 serial-interface model."""
from __future__ import annotations

from typing import Dict, List, Tuple

import cocotb

from census_common import boot, push_schedule, run


class St7735:
    """Independent Sitronix ST7735 4-line serial interface (write mode, datasheet section 9.4):
    with CSX low, SDA is sampled on each SCL rising edge, MSB first; D/CX is sampled with the
    last bit of a byte (0 command, 1 parameter or pixel data). Implements COLMOD (16-bit
    RGB565), CASET, RASET, RAMWR into a frame memory, DISPON and NOP. Checks the write timing
    limits: SCL cycle >= 66 ns, SCL high and low >= 15 ns, SDA setup and hold >= 10 ns
    (no change on the sampling edge), CSX low >= 45 ns before the first SCL rise."""

    def __init__(self):
        self.t = 0
        self.prev = (1, 0, 0, 0)
        self.acc, self.n = 0, 0
        self.cmd = None
        self.params: List[int] = []
        self.colmod = None
        self.cols = self.rows = (0, 0)
        self.fb: Dict[Tuple[int, int], int] = {}
        self.ptr = None
        self.disp_on = False
        self.log: List[str] = []
        self.last_rise = self.last_fall = self.last_sda = self.cs_fall = -10**9
        self.errors: List[str] = []

    def step(self, cs: int, scl: int, sda: int, dc: int) -> None:
        t = self.t
        pcs, pscl, psda, pdc = self.prev
        if cs != pcs and not cs:
            self.cs_fall = t
            self.acc, self.n = 0, 0
        if sda != psda:
            if scl and not pscl:
                self.errors.append(f"t={t}: SDA changed on the SCL rise")
            self.last_sda = t
        if scl and not pscl and not cs:
            if t - self.last_rise < 4:
                self.errors.append(f"t={t}: SCL cycle {(t - self.last_rise) * 20} ns")
            if t - self.last_fall < 1 or t - self.last_sda < 1:
                self.errors.append(f"t={t}: SCL low / SDA setup too short")
            if t - self.cs_fall < 3:
                self.errors.append(f"t={t}: CSX setup {(t - self.cs_fall) * 20} ns")
            self.last_rise = t
            self.acc = (self.acc << 1) | sda
            self.n += 1
            if self.n == 8:
                self._byte(self.acc, dc)
                self.acc, self.n = 0, 0
        if pscl and not scl:
            self.last_fall = t
        self.prev = (cs, scl, sda, dc)
        self.t += 1

    def _byte(self, b: int, dc: int) -> None:
        if not dc:
            self.cmd, self.params = b, []
            self.log.append(f"cmd {b:02x}")
            if b == 0x2C:
                self.ptr = [self.cols[0], self.rows[0]]
            elif b == 0x29:
                self.disp_on = True
            return
        self.params.append(b)
        p = self.params
        if self.cmd == 0x3A and len(p) == 1:
            self.colmod = b & 7
        elif self.cmd in (0x2A, 0x2B) and len(p) == 4:
            rng = ((p[0] << 8) | p[1], (p[2] << 8) | p[3])
            if self.cmd == 0x2A:
                self.cols = rng
            else:
                self.rows = rng
        elif self.cmd == 0x2C and len(p) % 2 == 0:
            assert self.colmod == 5, "RAMWR before COLMOD 16-bit"
            x, y = self.ptr
            self.fb[(x, y)] = (p[-2] << 8) | p[-1]
            x += 1
            if x > self.cols[1]:
                x, y = self.cols[0], y + 1
            self.ptr = [x, y]


def hdr_cmd(cmd: int, params: List[int] = ()) -> List[int]:
    out = [0x01, cmd]
    if params:
        out += [0x80 | len(params)] + list(params)
    return out


@cocotb.test()
async def test_census_st7735(dut):
    """COLMOD 16-bit, CASET 10..11, RASET 20..21, RAMWR four RGB565 pixels, DISPON, NOP, CSX
    high. The model's frame memory must hold the four pixels at the window."""
    px = [0xF800, 0x07E0, 0x001F, 0xFFFF]
    data = (hdr_cmd(0x3A, [0x05]) + hdr_cmd(0x2A, [0, 10, 0, 11]) + hdr_cmd(0x2B, [0, 20, 0, 21])
            + hdr_cmd(0x2C, [b for p in px for b in (p >> 8, p & 0xFF)]) + hdr_cmd(0x29) + hdr_cmd(0x00) + [0x00])
    lcd = St7735()
    h = await boot(dut, {2: "st7735_lcd"}, stream=True)
    try:
        def peer(t, uo, uio_out, uio_oe):
            if uio_oe & 0xF == 0xF:
                lcd.step(uio_out & 1, (uio_out >> 1) & 1, (uio_out >> 2) & 1, (uio_out >> 3) & 1)
            return 0, 0

        await run(h, 10 + 66 * len(data) + 200, peer=peer, pushes=push_schedule(2, data, 10, 66))
        want = {(10, 20): px[0], (11, 20): px[1], (10, 21): px[2], (11, 21): px[3]}
        assert lcd.log == ["cmd 3a", "cmd 2a", "cmd 2b", "cmd 2c", "cmd 29", "cmd 00"], lcd.log
        assert lcd.fb == want and lcd.disp_on, f"frame memory {lcd.fb}"
        assert lcd.prev[0] == 1, "CSX not released"
        assert not lcd.errors, lcd.errors[:5]
        dut._log.info(f"PASS test_census_st7735: {lcd.log}, pixels {lcd.fb} ({h.cycle} cycles)")
    finally:
        h.close()
