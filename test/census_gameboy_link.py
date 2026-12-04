"""Census: Game Boy link cable, internal-clock side (`gameboy_link.pasm`), against a partner Game
Boy using the external clock."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import bit, boot, edges, make_host_rx_cmd, run


class GameBoyPartner:
    """Independent external-clock Game Boy serial port: on each falling edge of SC it shifts the
    MSB of its byte out on its SO (our SI) two cycles later; on each rising edge it shifts our SO
    in. After 8 rising edges the transfer is complete and the next byte is loaded."""

    def __init__(self, out: List[int]):
        self.out = list(out)
        self.sr = self.out.pop(0)
        self.rx = 0
        self.n = 0
        self.got: List[int] = []
        self.prev_sc = 1
        self.si = 1
        self.pending = None

    def __call__(self, t: int, uo: int, uio_out: int, uio_oe: int):
        sc, so = uo & 1, (uo >> 1) & 1
        if self.pending is not None and t >= self.pending[0]:
            self.si = self.pending[1]
            self.pending = None
        if self.prev_sc == 1 and sc == 0:
            self.pending = (t + 2, (self.sr >> 7) & 1)
            self.sr = (self.sr << 1) & 0xFF
        if self.prev_sc == 0 and sc == 1:
            self.rx = ((self.rx << 1) | so) & 0xFF
            self.n += 1
            if self.n == 8:
                self.got.append(self.rx)
                self.n, self.rx = 0, 0
                self.sr = self.out.pop(0) if self.out else 0xFF
        self.prev_sc = sc
        return self.si, 0


@cocotb.test()
async def test_census_gameboy_link(dut):
    """Three full-duplex transfers at 8192 Hz: the chip sends 0x01, 0x55, 0xC3 while the partner
    sends 0x02, 0xAA, 0x3C. Checks both directions, the SC period and duty, and that SO changes
    only while SC is low and well before the rising edge."""
    mine, theirs = [0x01, 0x55, 0xC3], [0x02, 0xAA, 0x3C]
    partner = GameBoyPartner(theirs)
    h = await boot(dut, {0: "gameboy_link"}, host={0: mine[:1]})
    try:
        tr, rx = [], []
        for k, b in enumerate(mine):
            if k:
                await h.send_cmd(make_host_rx_cmd(0, b))
            tr += await run(h, 8 * 6104 + 400, peer=partner, ui=1)
            rx.append(await h.read_host_tx(0))
        assert partner.got == mine, f"partner received {[hex(x) for x in partner.got]}"
        assert rx == theirs, f"chip received {[hex(x) for x in rx]}"
        sc, so = bit(tr, "uo", 0), bit(tr, "uo", 1)
        rises = [t for t in edges(sc) if sc[t] == 1]
        falls = [t for t in edges(sc) if sc[t] == 0]
        per = {b - a for a, b in zip(rises, rises[1:]) if b - a < 6200}
        lows = {r - f for f, r in zip(falls, rises)}
        assert per == {6104} and lows == {3052}, f"SC periods {per}, lows {lows}"
        for e in edges(so):
            f = max(x for x in falls if x <= e)
            assert e - f <= 5 and sc[e] == 0, f"SO changes {e - f} cycles after SC falls"
        dut._log.info(f"PASS test_census_gameboy_link: chip->partner {partner.got}, partner->chip {rx}, "
                      f"SC {50e6 / 6104:.2f} Hz")
    finally:
        h.close()
