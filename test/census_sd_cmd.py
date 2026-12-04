"""Census: SD card host on the SD-bus CMD line (`sd_cmd_host.pasm`) against an independent SD card
model (SD Physical Layer Simplified Specification: command/response tokens, CRC7, N_CR, N_CC)."""
from __future__ import annotations

from typing import List, Optional

import cocotb

from census_common import bit, boot, edges, push_schedule, run

CMD, CLK = 0, 1  # uio pins (lane 2 pins 0 and 1)


def crc7(bits: List[int]) -> int:
    """SD CRC7, G(x) = x^7 + x^3 + 1, MSB first."""
    crc = 0
    for b in bits:
        fb = ((crc >> 6) & 1) ^ b
        crc = (crc << 1) & 0x7F
        if fb:
            crc ^= 0x09
    return crc


def to_bits(data: List[int]) -> List[int]:
    return [(d >> (7 - k)) & 1 for d in data for k in range(8)]


def token(start_trans: int, index: int, arg: int, bad_crc: bool = False) -> List[int]:
    """48-bit command/response token as 6 bytes: start bit, transmission bit, 6-bit index,
    32-bit argument, CRC7, end bit."""
    head = [(start_trans << 6) | index] + [(arg >> s) & 0xFF for s in (24, 16, 8, 0)]
    c = crc7(to_bits(head)) ^ (1 if bad_crc else 0)
    return head + [(c << 1) | 1]


class SdCard:
    """Independent SD card on the CMD line: samples CMD on CLK rising edges; a command token is a
    start bit 0 and a transmission bit 1, then 46 more bits. A token with a bad CRC7 or end bit
    gets no response (as the spec requires). CMD0 resets the card (no response). CMD8 gets an
    R7 that echoes the voltage and check pattern, its start bit sampled N_CR = 2 clocks after the
    command's end bit; the card changes CMD 2 cycles after CLK falls and releases it after the
    response's end bit. Records the clocks before the first command (>= 74 needed) and between
    the end of a command or response and the next command (N_CC/N_RC >= 8)."""

    NCR = 2

    def __init__(self):
        self.prev_clk = 0
        self.rises = 0
        self.tok: List[int] = []
        self.last_end: Optional[int] = None
        self.first_cmd_rise: Optional[int] = None
        self.gaps: List[int] = []
        self.commands: List[dict] = []
        self.resp: List[int] = []  # bits to send
        self.resp_start = None  # rise index at which resp[0] must be sampled
        self.drive: Optional[int] = None  # level the card drives, None = released
        self.pending = None  # (cycle, level) of the next change
        self.bus = 1
        self.contention = False
        self.wire: List[int] = []  # CMD level on every cycle

    def __call__(self, t: int, uo: int, uio_out: int, uio_oe: int):
        clk = (uio_out >> CLK) & 1 if (uio_oe >> CLK) & 1 else 0  # pull-down when not driven
        host_drives = (uio_oe >> CMD) & 1
        if self.pending is not None and t >= self.pending[0]:
            self.drive = self.pending[1]
            self.pending = None
        if host_drives and self.drive is not None:
            self.contention = True
        self.bus = (uio_out >> CMD) & 1 if host_drives else (self.drive if self.drive is not None else 1)
        self.wire.append(self.bus)
        if self.prev_clk == 1 and clk == 0 and self.resp_start is not None:
            k = self.rises - self.resp_start + 1  # index of the bit to put out for the next rise
            if 0 <= k < len(self.resp):
                self.pending = (t + 2, self.resp[k])
            elif k == len(self.resp):
                self.pending = (t + 2, None)
                self.resp_start = None
                self.last_end = self.rises
        if self.prev_clk == 0 and clk == 1:
            self.rises += 1
            self.sample(self.bus)
        self.prev_clk = clk
        return 0, (self.bus << CMD)

    def sample(self, v: int) -> None:
        if self.resp_start is not None:
            return
        if not self.tok and v == 1:
            return
        self.tok.append(v)
        if len(self.tok) == 2 and self.tok[1] != 1:
            self.tok = []  # not a host token
        if len(self.tok) < 48:
            return
        b = self.tok
        self.tok = []
        start_rise = self.rises - 47
        if self.first_cmd_rise is None:
            self.first_cmd_rise = start_rise
        elif self.last_end is not None:
            self.gaps.append(start_rise - self.last_end - 1)
        index = sum(x << (5 - i) for i, x in enumerate(b[2:8]))
        arg = sum(x << (31 - i) for i, x in enumerate(b[8:40]))
        ok = crc7(b[:40]) == sum(x << (6 - i) for i, x in enumerate(b[40:47])) and b[47] == 1
        self.commands.append({"index": index, "arg": arg, "crc_ok": ok})
        self.last_end = self.rises
        if ok and index == 8:
            self.resp = to_bits(token(0, 8, arg & 0xFFF))
            self.resp_start = self.rises + self.NCR


async def sd_transaction(h, card: SdCard, ctl: int, tok: List[int], nread: int, trace: list) -> List[int]:
    """Queue control byte + token (4 at once, the rest streamed in time) and run until the
    program has published `nread` bytes, reading each when the clock has stopped and sending a
    byte to continue (none after the last)."""
    data = [ctl] + tok
    pushes = push_schedule(2, data[:4], 0, 70)
    # token byte j is read after the N idle clocks and j bytes (1000 cycles each); the FIFO is 4 deep
    pushes.update(push_schedule(2, data[4:], ctl * 125 + 500, 1000))
    got: List[int] = []
    t, last_edge, prev = 0, 0, None
    while True:
        chunk = {k - t: v for k, v in pushes.items() if t <= k < t + 50}
        tr = await run(h, 50, peer=card, pushes=chunk, uio_in=card.bus << CMD)
        trace += tr
        for k, p in enumerate(tr):
            c = (p[1] >> CLK) & 1
            if prev is not None and c != prev:
                last_edge = t + k
            prev = c
        t += 50
        assert t < 100_000, f"transaction stuck: read {got}, card {card.commands}, rises {card.rises}"
        if t - last_edge > 400 and t > max(pushes) + 1 and prev == 0:
            if len(got) == nread:
                break
            got.append(await h.read_host_tx(2))
            if len(got) < nread:
                pushes = push_schedule(2, [0x00], t + 10, 64)
            last_edge = t
    return got


@cocotb.test()
async def test_census_sd_cmd(dut):
    """SD bus CMD line at 400 kHz: 80 power-up clocks and CMD0 (no response), CMD8 with check
    pattern 0xAA and 0x5A (R7 echoed by the card, CRC7 checked on both sides of the test), and a
    CMD8 with a corrupted CRC7, which the card ignores: the host times out after 64 clocks and
    reports 0xFF. Checks the clock (<= 400 kHz, high and low >= 1 us), CMD changing only while
    CLK is low, no bus contention, >= 74 power-up clocks and >= 8 clocks between commands."""
    card = SdCard()
    h = await boot(dut, {2: "sd_cmd_host"}, stream=True)
    trace: list = []
    try:
        r = await sd_transaction(h, card, 80, token(1, 0, 0), 0, trace)
        r = await sd_transaction(h, card, 9, token(1, 8, 0x1AA), 6, trace)
        assert r == token(0, 8, 0x1AA), f"R7 for 0x1AA: {[hex(x) for x in r]}"
        r = await sd_transaction(h, card, 9, token(1, 8, 0x15A), 6, trace)
        assert r == token(0, 8, 0x15A), f"R7 for 0x15A: {[hex(x) for x in r]}"
        r = await sd_transaction(h, card, 9, token(1, 8, 0x1AA, bad_crc=True), 1, trace)
        assert r == [0xFF], f"no-response report {r}"
        assert [(c["index"], c["arg"], c["crc_ok"]) for c in card.commands] == [
            (0, 0, True), (8, 0x1AA, True), (8, 0x15A, True), (8, 0x1AA, False)], card.commands
        assert not card.contention, "host and card drove CMD at the same time"
        assert card.first_cmd_rise >= 74 + 1, f"{card.first_cmd_rise - 1} power-up clocks"
        assert min(card.gaps) >= 8, f"clocks between commands {card.gaps}"
        clk = bit(trace, "uio", CLK)
        oe = bit(trace, "oe", CLK)
        assert all(oe[2:]), "CLK not driven"
        rises = [t for t in edges(clk) if clk[t] == 1]
        falls = [t for t in edges(clk) if clk[t] == 0]
        per = [b - a for a, b in zip(rises, rises[1:])]
        assert min(per) >= 125, f"CLK period {min(per)} cycles (< 2.5 us, > 400 kHz)"
        assert min(f - r for r in rises for f in falls if f > r and f - r < 200) >= 50, "CLK high < 1 us"
        assert min(r - f for f in falls for r in rises if r > f and r - f < 200) >= 50, "CLK low < 1 us"
        cmd = card.wire
        for e in edges(cmd):
            assert clk[e] == 0, f"CMD changes while CLK is high at {e}"
        dut._log.info(f"PASS test_census_sd_cmd: commands {card.commands}, gaps {card.gaps} clocks, "
                      f"periods {sorted(set(per))[:4]} cycles")
    finally:
        h.close()
