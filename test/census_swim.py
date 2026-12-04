"""Census: STM8 SWIM host (`swim_host.pasm`) against an independent STM8 SWIM target model."""
from __future__ import annotations

from typing import Dict, List

import cocotb

from census_common import US, boot
from rp2350_loader import encode_stream_spi_word_cycles, make_host_rx_cmd

SWIM_CLK_NS = 125  # SWIM clock HSI/2 = 8 MHz (UM0470 3.2 step 8)
NS = 20


def parity(v: int) -> int:
    return bin(v).count("1") & 1


def host_frame(bits: List[int]) -> List[int]:
    """The operation bytes `swim_host.pasm` takes to send `bits`: N, then two bytes MSB first."""
    padded = bits + [0] * (16 - len(bits))
    return [len(bits), sum(b << (7 - k) for k, b in enumerate(padded[:8])),
            sum(b << (7 - k) for k, b in enumerate(padded[8:]))]


def cmd_bits(c: int) -> List[int]:
    b = [(c >> k) & 1 for k in (2, 1, 0)]
    return [0] + b + [parity(c)]


def byte_bits(v: int) -> List[int]:
    return [0] + [(v >> k) & 1 for k in range(7, -1, -1)] + [parity(v)]


class Stm8Swim:
    """Independent STM8 SWIM target (ST UM0470). OFF mode: waits for SWIM low >= 16 us, then
    4 pulses at about 1 kHz and 4 at about 2 kHz (the frequency ratio, here required to be
    1.8..2.2, is what the STM8 detects), then sends the synchronization frame, 128 SWIM clocks
    low (16 us), 50 us later. Active, low speed: a bit begins with a falling edge; a low of
    <= 8 SWIM clocks is a 1, >= 9 a 0 (3.3.2). Host frames: header 0, 3-bit command + parity,
    or 8-bit data + parity; the target answers each with an ACK (a 1 bit, 2 clocks low then 20
    high, 1 us after the frame), or a NACK on a parity error. Commands: SRST, ROTF and WOTF
    with N, a 24-bit address and data (3.5). For ROTF it sends data frames (header 1, data,
    parity) and waits for the host's ACK. It also records the host's bit timing."""

    def __init__(self):
        self.t = 0
        self.prev = 1
        self.fall = 0
        self.rise = 0
        self.state = "off"
        self.falls: List[int] = []
        self.rises: List[int] = []
        self.drive: List[tuple] = []
        self.mem: Dict[int, int] = {}
        self.bits: List[int] = []
        self.proto = "CMD"
        self.log: List[str] = []
        self.host_lows: List[float] = []
        self.host_bit_ns: List[float] = []
        self.entry_ratio = None
        self.busy_until = -1
        self.expect_host_ack = False
        self.acks = 0

    def _send_bits(self, at: int, bits: List[int]) -> int:
        for b in bits:
            low = (2 if b else 20) * SWIM_CLK_NS // NS
            self.drive.append((at, at + low))
            at += 22 * SWIM_CLK_NS // NS
        self.busy_until = at
        return at

    def _ack(self, ok: bool) -> None:
        # after the host's last bit time (22 clocks from its falling edge) and 1 us more
        self._send_bits(self.fall + 22 * SWIM_CLK_NS // NS + 1 * US, [1 if ok else 0])
        self.acks += ok

    def _frame(self, bits: List[int]) -> None:
        if bits[0] != 0:
            self.log.append("bad header")
            return
        data = bits[1:-1]
        v = sum(b << (len(data) - 1 - k) for k, b in enumerate(data))
        ok = parity(v) == bits[-1]
        self._ack(ok)
        if not ok:
            self.log.append("parity error")
            return
        p = self.proto
        if p == "CMD":
            self.cmd = v
            self.log.append({0: "SRST", 1: "ROTF", 2: "WOTF"}.get(v, f"cmd {v}"))
            self.proto = "N" if v in (1, 2) else "CMD"
        elif p == "N":
            self.n, self.addr, self.proto = v, 0, "A1"
        elif p in ("A1", "A2", "A3"):
            self.addr = (self.addr << 8) | v
            self.proto = {"A1": "A2", "A2": "A3", "A3": "D"}[p]
            if p == "A3":
                self.log.append(f"@{self.addr:06x} N={self.n}")
                if self.cmd == 1:  # ROTF: send the data after the ACK
                    self._send_rotf()
        elif p == "D":
            self.mem[self.addr] = v
            self.log.append(f"W {self.addr:06x}={v:02x}")
            self.addr += 1
            self.n -= 1
            if self.n == 0:
                self.proto = "CMD"

    def _send_rotf(self) -> None:
        v = self.mem.get(self.addr, 0)
        self.log.append(f"R {self.addr:06x}={v:02x}")
        start = self.busy_until + 2 * US
        self._send_bits(start, [1] + [(v >> k) & 1 for k in range(7, -1, -1)] + [parity(v)])
        self.expect_host_ack = True
        self.addr += 1
        self.n -= 1
        if self.n == 0:
            self.proto = "CMD"

    def step(self, host_low: bool) -> int:
        t = self.t
        dev_low = any(a <= t < b for a, b in self.drive)
        bus = 0 if (host_low or dev_low) else 1
        if self.prev == 1 and bus == 0 and not dev_low:
            self.fall = t
            self.falls.append(t)
        if self.prev == 0 and bus == 1 and not any(a < t <= b for a, b in self.drive):
            low_ns = (t - self.fall) * NS
            self.rises.append(t)
            if self.state == "off":
                self._entry_check()
            elif self.state == "active":
                if len(self.falls) >= 2 and self.bits:
                    self.host_bit_ns.append((self.fall - self.falls[-2]) * NS)
                self.host_lows.append(low_ns / 1000)
                b = 1 if low_ns <= 8 * SWIM_CLK_NS else 0
                if self.expect_host_ack:
                    self.expect_host_ack = False
                    self.log.append("host ACK" if b else "host NACK")
                else:
                    self.bits.append(b)
                    need = 5 if self.proto == "CMD" else 10
                    if len(self.bits) == need:
                        self._frame(self.bits)
                        self.bits = []
        if self.state == "sync" and t == self.sync_at:
            self.drive.append((t, t + 128 * SWIM_CLK_NS // NS))
            self.state = "active"
            self.falls = []
        self.prev = bus
        self.t += 1
        return bus

    def _entry_check(self) -> None:
        f, r = self.falls, self.rises
        if len(f) >= 9 and len(r) >= 9:
            first_low = (r[-9] - f[-9]) * NS / 1000
            per = [(r[k] - r[k - 1]) for k in range(len(r) - 8, len(r))]
            slow, fast = per[:4], per[4:]
            if first_low >= 16 and max(slow) - min(slow) < 0.05 * slow[0] and max(fast) - min(fast) < 0.05 * fast[0]:
                ratio = (sum(slow) / 4) / (sum(fast) / 4)
                if 1.8 <= ratio <= 2.2:
                    self.entry_ratio = ratio
                    self.entry_periods_us = (sum(slow) / 4 * NS / 1000, sum(fast) / 4 * NS / 1000)
                    self.state = "sync"
                    self.sync_at = self.t + 50 * US
                    self.log.append("entry")


@cocotb.test()
async def test_census_swim(dut):
    """UM0470 activation and a debug access: entry sequence (the program's start) and
    synchronization frame, WOTF of
    0xA0 to SWIM_CSR (0x7F80), then ROTF of SWIM_CSR, which must read back 0xA0. The session is
    streamed (no host readback until the end), so sigrok sees it whole. Checks every frame is
    ACKed, the host's bit lows (0: 2.5 us, 1: 0.26 us) and 22-clock bit times, and the byte
    the program publishes."""
    h = await boot(dut, {2: "swim_host"}, stream=True)
    try:
        tgt = Stm8Swim()
        ops = [host_frame(cmd_bits(2)), host_frame(byte_bits(1)), host_frame(byte_bits(0x00)),
               host_frame(byte_bits(0x7F)), host_frame(byte_bits(0x80)), host_frame(byte_bits(0xA0)),
               host_frame(cmd_bits(1)), host_frame(byte_bits(1)), host_frame(byte_bits(0x00)),
               host_frame(byte_bits(0x7F)), host_frame(byte_bits(0x80)) + [0x80]]
        # stream each operation once the target has answered the previous one
        queue: List[int] = []
        done_marks = [0]
        nxt = 0
        bus = 1
        t = 0
        idle_since = 0
        while nxt < len(ops) or queue or t < idle_since + 2000:
            progress = len(tgt.log) + tgt.acks
            if not queue and nxt < len(ops) and progress > done_marks[-1] and t >= idle_since + 200:
                done_marks.append(progress)
                for b in ops[nxt]:
                    queue += encode_stream_spi_word_cycles(make_host_rx_cmd(2, b), 0)
                nxt += 1
            ui = queue.pop(0) if queue else 0
            _, uio_out, uio_oe = await h.step(1, ui, 0xFE | bus)
            assert (uio_out & 1) == 0, "SWIM pad driven high"
            bus = tgt.step(bool(uio_oe & 1))
            if tgt.t - 1 < tgt.busy_until or (tgt.prev == 0):
                idle_since = t
            t += 1
            assert t < 1_000_000, f"SWIM session stalled: {tgt.log}"
        h.flush()
        got = await h.read_host_tx(2)
        assert tgt.log == ["entry", "WOTF", "@007f80 N=1", "W 007f80=a0", "ROTF", "@007f80 N=1",
                           "R 007f80=a0", "host ACK"], f"target log {tgt.log}"
        assert tgt.acks == 11, f"{tgt.acks} ACKs"
        assert got == 0xA0, f"host read {got:#x}"
        slow, fast = tgt.entry_periods_us
        assert abs(slow - 1000) < 10 and abs(fast - 500) < 5, f"entry pulse periods {slow}, {fast} us"
        lows = sorted(set(round(x, 2) for x in tgt.host_lows))
        assert all(abs(x - 2.5) < 0.05 or abs(x - 0.26) < 0.05 for x in tgt.host_lows), f"host lows {lows} us"
        bits = sorted(set(x for x in tgt.host_bit_ns if x < 3000))
        assert all(2750 * 0.97 <= x <= 2750 * 1.03 for x in bits), f"host bit times {bits} ns"
        dut._log.info(f"PASS test_census_swim: {tgt.log}, entry ratio {tgt.entry_ratio:.3f} "
                      f"periods {tgt.entry_periods_us} us, host lows {lows} us, bit times {bits} ns")
    finally:
        h.close()
