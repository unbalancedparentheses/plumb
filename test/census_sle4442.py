"""Census: SLE 4442 reader (`sle4442_reader.pasm`) against an independent SLE 4442 card model."""
from __future__ import annotations

from typing import Dict, List

import cocotb

from census_common import US, boot, push_schedule, run
from rp2350_loader import make_host_rx_cmd

ATR = [0xA2, 0x13, 0x10, 0x91]


class Sle4442:
    """Independent SLE 4442 card (Infineon SLE 4432/4442 data sheet), I/O open drain:
    - Reset: a CLK pulse while RST is high; when RST falls the card puts ATR bit 0 on I/O, and
      each later CLK falling edge the next bit (32 bits, LSB first, A2 13 10 91), then releases.
    - Command entry: START = I/O falling while CLK is high; 24 bits (control, address, data,
      LSB first) sampled on CLK rising edges; then a 25th clock with I/O low, during which
      STOP = I/O rising while CLK is high.
    - READ MAIN MEMORY (0x30, addr): outgoing data from addr to the end of memory, one bit per CLK
      falling edge starting with the CLK fall that ends the STOP clock.
    Output changes `tpd` cycles after the event (1 us). Checks the limits we use for these cards
    (values from memory of the data sheet, not re-checked): fCLK <= 50 kHz, CLK high and low
    >= 9 us, I/O stable >= 1 us around each command-bit CLK rise, START/STOP >= 4 us after CLK
    rises and before it falls, and that the reader never drives I/O high while the card pulls
    it low."""

    def __init__(self, mem: Dict[int, int], tpd: int = 50):
        self.mem = [0xFF] * 256
        for a, v in mem.items():
            self.mem[a] = v
        self.tpd = tpd
        self.t = 0
        self.prev = (0, 0, 1)
        self.pull = False
        self.sched: List[tuple] = []
        self.mode = None  # 'atr', 'cmd', 'out'
        self.out_bits: List[int] = []
        self.reset_clk = False
        self.cmd_bits: List[int] = []
        self.last_rise = self.last_fall = self.last_io = self.start_t = -10**9
        self.log: List[str] = []
        self.errors: List[str] = []

    def _emit_next(self, t: int) -> None:
        if self.out_bits:
            self.sched.append((t + self.tpd, self.out_bits.pop(0) == 0))
        else:
            self.sched.append((t + self.tpd, False))
            self.mode = None

    def step(self, rst: int, clk: int, rd_oe: int, rd_out: int) -> int:
        t = self.t
        while self.sched and self.sched[0][0] <= t:
            self.pull = self.sched.pop(0)[1]
        if rd_oe and rd_out and self.pull:
            self.errors.append(f"t={t}: reader drives I/O high against the card")
        io = 0 if (self.pull or (rd_oe and not rd_out)) else 1
        prst, pclk, pio = self.prev
        if io != pio:
            if clk and pclk and self.mode != "out" and self.mode != "atr":
                if t - self.last_rise < 4 * US:
                    self.errors.append(f"t={t}: START/STOP {(t - self.last_rise) / US} us after CLK rise")
                if io == 0:
                    self.mode, self.cmd_bits, self.start_t = "cmd", [], t
                elif self.mode == "cmd":
                    self._stop()
            if self.mode == "cmd" and t - self.last_rise < US:
                self.errors.append(f"t={t}: I/O hold {(t - self.last_rise) / US} us after CLK rise")
            self.last_io = t
        if clk and not pclk:
            if t - self.last_fall < 9 * US and self.last_fall > 0:
                self.errors.append(f"t={t}: CLK low {(t - self.last_fall) / US} us")
            if t - self.last_rise < 20 * US:
                self.errors.append(f"t={t}: CLK period {(t - self.last_rise) / US} us (> 50 kHz)")
            if rst:
                self.reset_clk = True
            elif self.mode == "cmd":
                if t - self.last_io < US:
                    self.errors.append(f"t={t}: I/O setup {(t - self.last_io) / US} us")
                self.cmd_bits.append(io)
            self.last_rise = t
        if pclk and not clk:
            if t - self.last_rise < 9 * US:
                self.errors.append(f"t={t}: CLK high {(t - self.last_rise) / US} us")
            if self.mode == "cmd" and self.start_t > self.last_rise and t - self.start_t < 4 * US:
                self.errors.append(f"t={t}: CLK fell {(t - self.start_t) / US} us after START")
            self.last_fall = t
            if self.mode in ("atr", "out"):
                self._emit_next(t)
        if rst and not prst:
            self.reset_clk = False
        if prst and not rst and self.reset_clk:
            self.mode = "atr"
            self.out_bits = [(b >> k) & 1 for b in ATR for k in range(8)]
            self.log.append("RESET")
            self._emit_next(t)
        self.prev = (rst, clk, io)
        self.t += 1
        return io

    def _stop(self) -> None:
        b = self.cmd_bits
        if len(b) != 25 or b[24] != 0:
            self.errors.append(f"command of {len(b)} clocks (want 24 bits and the STOP clock)")
            self.mode = None
            return
        c, a, d = (sum(x << k for k, x in enumerate(b[8 * i:8 * i + 8])) for i in range(3))
        self.log.append(f"CMD {c:02x} {a:02x} {d:02x}")
        if c == 0x30:
            self.mode = "out"
            self.out_bits = [(v >> k) & 1 for v in self.mem[a:] for k in range(8)]
        else:
            self.mode = None


@cocotb.test()
async def test_census_sle4442(dut):
    """Reset and read the ATR (A2 13 10 91), then READ MAIN MEMORY at 0xFC and read the four
    outgoing bytes (DE AD BE EF) to the end of memory."""
    card = Sle4442({0xFC: 0xDE, 0xFD: 0xAD, 0xFE: 0xBE, 0xFF: 0xEF})
    h = await boot(dut, {2: "sle4442_reader"}, stream=True)
    io = 1
    try:
        def peer(t, uo, uio_out, uio_oe):
            nonlocal io
            io = card.step(uio_out & 1, (uio_out >> 1) & 1, (uio_oe >> 2) & 1, (uio_out >> 2) & 1)
            return 0, io << 2

        async def read4() -> List[int]:
            out = [await h.read_host_tx(2)]
            for _ in range(3):
                await h.send_cmd(make_host_rx_cmd(2, 0x00))
                await run(h, 20, peer=peer, uio_in=io << 2)
                out.append(await h.read_host_tx(2))
            return out

        await run(h, 36_000, peer=peer, pushes=push_schedule(2, [0x01], 10, 64), uio_in=io << 2)
        atr = await read4()
        await run(h, 70_000, peer=peer, pushes=push_schedule(2, [0x02, 0x30, 0xFC, 0x00, 0x03], 10, 64),
                  uio_in=io << 2)
        data = await read4()
        assert atr == ATR, f"ATR {[hex(x) for x in atr]}"
        assert card.log == ["RESET", "CMD 30 fc 00"], (card.log, card.errors[:5], card.cmd_bits)
        assert data == [0xDE, 0xAD, 0xBE, 0xEF], f"data {[hex(x) for x in data]}"
        assert card.mode is None, f"card still in mode {card.mode}"
        assert not card.errors, card.errors[:5]
        dut._log.info(f"PASS test_census_sle4442: ATR {[hex(x) for x in atr]}, "
                      f"main memory FC..FF {[hex(x) for x in data]} ({h.cycle} cycles)")
    finally:
        h.close()
