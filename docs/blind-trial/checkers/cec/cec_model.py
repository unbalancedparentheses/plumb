"""
Independent HDMI CEC bus model for the blind trial (checker side).

Written from the CEC specification only (HDMI 1.3a Supplement 1 "Consumer Electronics Control",
sections CEC 5 to CEC 9; the 1.4 supplement keeps the same line timing). It never looks at the
implementer's firmware.

One CEC line, open drain, wired-AND, external pull-up:

    line = 0 if any device pulls low else 1

Three pieces, all clocked in chip cycles at 50 MHz (1 cycle = 20 ns, 1 ms = 50,000 cycles):

* ``CecChecker``: the far end. It is a follower (decodes the start bit, header and data blocks
  from the line, acknowledges or negatively acknowledges each block as the test chooses, with
  the broadcast inversion) and a monitor of the device under test (DUT), whose own pull-down it
  sees separately from the line. Every rule it checks records a ``Violation`` with the cycle.
* ``CecInitiator``: a pure-Python initiator written from the spec at nominal timing. It is the
  competing initiator for arbitration tests and the reference DUT for the model's self-test.
  Its timing and its rule-following can be changed to plant faults.
* ``run_bus``: an event-driven loop that wires agents together without a simulator (for the
  self-test). The cocotb test calls the same ``observe`` methods once per chip cycle.

Calling convention (identical in both loops). At an observation cycle ``c`` the caller computes
``line(c)`` from every pull-down in force at ``c`` and calls ``observe(c, ...)`` on every agent.
An agent may then change its pull-down; the change takes effect at ``c + 1``. Between two calls
the inputs are taken to be constant. A caller that does not call every cycle must call every
agent at each agent's ``wake`` cycle and at ``c + 1`` whenever any pull-down changed at ``c``.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Set

CYCLES_PER_MS = 50_000
INF = 1 << 62


def ms(x: float) -> int:
    return int(round(x * CYCLES_PER_MS))


# ---------------------------------------------------------------- spec windows (CEC 5.2, 9.1)
START_LOW_MIN, START_LOW_NOM, START_LOW_MAX = ms(3.5), ms(3.7), ms(3.9)       # Figure 3 (a)
START_PER_MIN, START_PER_NOM, START_PER_MAX = ms(4.3), ms(4.5), ms(4.7)       # Figure 3 (b)
ONE_LOW_MIN, ONE_LOW_NOM, ONE_LOW_MAX = ms(0.4), ms(0.6), ms(0.8)             # Figure 4 T1, T2
ZERO_LOW_MIN, ZERO_LOW_NOM, ZERO_LOW_MAX = ms(1.3), ms(1.5), ms(1.7)          # Figure 4 T5, T6
BIT_PER_MIN, BIT_PER_NOM, BIT_PER_MAX = ms(2.05), ms(2.4), ms(2.75)           # Figure 4 T7, T8
SAMPLE_MIN, SAMPLE_NOM, SAMPLE_MAX = ms(0.85), ms(1.05), ms(1.25)             # Figure 4 T3, T4
FOLLOWER_RESPONSE_MAX = ms(0.35)                                              # Figure 5 T1
FOLLOWER_RELEASE_MIN, FOLLOWER_RELEASE_NOM, FOLLOWER_RELEASE_MAX = ms(1.3), ms(1.5), ms(1.7)

# Signal free time, in nominal data bit periods, measured from the start (falling edge) of the
# final bit of the previous frame (CEC 9.1, Table 4).
SFT_SAME_INITIATOR = (7, 10)   # present initiator, next frame right after its previous frame
SFT_NEW_INITIATOR = (5, 7)     # a different initiator sent the previous frame
SFT_RETRY = (3, 5)             # previous attempt of this initiator was unsuccessful

BROADCAST = 0xF
MAX_BLOCKS = 16
# A frame is over when no bit starts within this time of the previous bit's start. It is longer
# than T8 (2.75 ms) so that a late bit is reported as a bit-period violation inside the frame,
# and shorter than the smallest signal free time (3 bit periods), so a new frame is never merged.
FRAME_GAP = 3 * BIT_PER_NOM - 1                # header + up to 15 opcode/operand blocks ("16 * 10 bits")


@dataclass
class Violation:
    cycle: int
    rule: str
    detail: str

    def __str__(self) -> str:
        return f"cycle {self.cycle}: [{self.rule}] {self.detail}"


@dataclass
class Block:
    byte: int
    eom: int
    ack_line: int       # line level read at the ACK bit's sample point
    acked: bool         # ACK sense applied: directed 0 = ack, broadcast 1 = not rejected


@dataclass
class BusFrame:
    """A frame as the follower decodes it from the line."""
    start: int
    blocks: List[Block] = field(default_factory=list)
    partial_bits: List[int] = field(default_factory=list)
    final_bit_fall: int = -1
    end_reason: str = ""          # eom / nack / truncated
    by_dut: bool = False          # the DUT began this frame's start bit
    extra_blocks: int = 0         # blocks seen after EOM=1 or after a NACK

    @property
    def data(self) -> bytes:
        return bytes(b.byte for b in self.blocks)


@dataclass
class DutFrame:
    """A frame as the DUT drove it (its own pull-down), with what it should have read back."""
    start: int
    start_low: int = 0
    start_period: int = 0
    bits: List[int] = field(default_factory=list)       # logical bits the DUT sent
    reads: List[int] = field(default_factory=list)      # line at the nominal sample point
    falls: List[int] = field(default_factory=list)      # falling edge of every data bit
    sft: int = 0                                         # cycles since the previous final bit
    sft_needed: int = 0
    stop_cause: str = ""          # why the DUT had to stop: eom / nack / lost / eom_lost / ""
    stop_at: int = -1             # bit index after which the DUT must not send
    end: int = -1                 # cycle the frame was closed
    expected_status: Optional[int] = None

    @property
    def blocks(self) -> List[int]:
        n = len(self.bits) // 10
        return [int("".join(map(str, self.bits[10 * i:10 * i + 8])), 2) for i in range(n)]

    @property
    def data(self) -> bytes:
        bs = self.bits
        out = []
        for i in range(0, len(bs) - 7, 10):
            out.append(int("".join(map(str, bs[i:i + 8])), 2))
        return bytes(out)


STATUS_DONE = 0x04
STATUS_LOST = 0x01
STATUS_NACK_MID = 0x03
STATUS_NACK_LAST = 0x09
STATUS_EOM_LOST = 0x32


class CecChecker:
    """Follower + DUT monitor. Call ``observe(cycle, dut_low, line)``; read ``low`` for the
    follower's own pull-down (in force from the next cycle)."""

    def __init__(self, address: int = 0, name: str = "follower"):
        self.address = address
        self.name = name
        # Test-chosen acknowledgement policy, applied to every frame until changed.
        self.nack_blocks: Set[int] = set()     # directed: block indices NOT acknowledged
        self.reject_blocks: Set[int] = set()   # broadcast: block indices rejected (pulled to 0)
        self.online = True                     # False: never acknowledges anything
        self.violations: List[Violation] = []
        self.notes: List[str] = []
        self.low = False
        self.wake = INF
        # line state
        self._line = 1
        self._last_fall = None        # last falling edge of the line (any device)
        self._t0 = None               # first observation cycle
        # follower decoder
        self.frames: List[BusFrame] = []
        self._st = "idle"
        self._t_start = 0
        self._bit_fall = 0
        self._nbits = 0
        self._bits: List[int] = []
        self._frame: Optional[BusFrame] = None
        self._closed = False          # EOM=1 acked, or NACK: frame logically over
        self._sample_at = INF
        self._timeout_at = INF
        self._ack_release_at = INF
        self._ack_drive_at = INF
        # DUT monitor
        self.dut_frames: List[DutFrame] = []
        self._dut_low = False
        self._dut_fall = 0
        self._df: Optional[DutFrame] = None
        self._d_sample_at = INF
        self._d_timeout_at = INF
        self._last_frame_by_dut: Optional[bool] = None
        self._last_frame_ok = True

    # ------------------------------------------------------------------ reporting
    def _v(self, cycle: int, rule: str, detail: str) -> None:
        self.violations.append(Violation(cycle, rule, detail))

    def _recompute_wake(self) -> None:
        self.wake = min(self._sample_at, self._timeout_at, self._ack_release_at,
                        self._ack_drive_at, self._d_sample_at, self._d_timeout_at)

    # ------------------------------------------------------------------ main entry
    def observe(self, c: int, dut_low: bool, line: int) -> None:
        if self._t0 is None:
            self._t0 = c
            self._line = line
        # Timed events strictly before c saw the old, constant inputs; events at c see new ones.
        self._timed(c, before=True)
        dut_low = bool(dut_low)
        if dut_low and line:
            self._v(c, "electrical", "DUT pulls low but the line reads high")
        if dut_low != self._dut_low:
            self._dut_edge(c, dut_low, line)
            self._dut_low = dut_low
        if line != self._line:
            if line == 0:
                self._line_fall(c)
            else:
                self._line_rise(c)
            self._line = line
        self._timed(c, before=False)
        self._recompute_wake()

    def finish(self, c: int) -> None:
        """Close any open frame at the end of a run (call with the last cycle + 1)."""
        self._timed(c + FRAME_GAP + 2, before=True)
        self._recompute_wake()

    # ------------------------------------------------------------------ timed events
    def _timed(self, c: int, before: bool) -> None:
        def due(t: int) -> bool:
            return t < c if before else t == c

        # Process in time order; loop because one event can schedule another.
        for _ in range(8):
            evs = [(self._ack_drive_at, 0), (self._ack_release_at, 1), (self._sample_at, 2),
                   (self._d_sample_at, 3), (self._timeout_at, 4), (self._d_timeout_at, 5)]
            evs = [e for e in evs if due(e[0])]
            if not evs:
                return
            t, k = min(evs)
            if k == 0:
                self._ack_drive_at = INF
                self.low = True
            elif k == 1:
                self._ack_release_at = INF
                self.low = False
            elif k == 2:
                self._sample_at = INF
                self._follower_sample(t, self._line)
            elif k == 3:
                self._d_sample_at = INF
                self._dut_sample(t, self._line)
            elif k == 4:
                self._timeout_at = INF
                self._follower_timeout(t)
            else:
                self._d_timeout_at = INF
                self._dut_timeout(t)

    # ================================================================== follower (line side)
    def _line_fall(self, c: int) -> None:
        prev_fall = self._last_fall
        self._last_fall = c
        if self._st == "idle":
            self._st = "start_low"
            self._t_start = c
            self._timeout_at = c + START_LOW_MAX + 1
        elif self._st == "start_high":
            per = c - self._t_start
            if not START_PER_MIN <= per <= START_PER_MAX:
                self._v(c, "line.start_period", f"start bit period {per} cycles, spec {START_PER_MIN}..{START_PER_MAX}")
            self._frame = BusFrame(start=self._t_start,
                                   by_dut=self._df is not None and abs(self._df.start - self._t_start) <= 2)
            self.frames.append(self._frame)
            self._bits = []
            self._closed = False
            self._st = "bits"
            self._new_bit(c)
        elif self._st == "bits":
            per = c - self._bit_fall
            if per < BIT_PER_MIN:
                self._v(c, "line.bit_period", f"bit period {per} cycles < min {BIT_PER_MIN} (an error a follower would notify)")
            elif per > BIT_PER_MAX:
                self._v(c, "line.bit_period", f"bit period {per} cycles > max {BIT_PER_MAX}")
            if self._closed and len(self._bits) % 10 == 0:
                self._frame.extra_blocks += 1
                self._v(c, "line.after_end", f"block {len(self._bits) // 10} starts after the frame ended ({self._frame.end_reason})")
            self._new_bit(c)
        elif self._st == "start_low":
            pass  # cannot happen: a fall needs a rise first

    def _new_bit(self, c: int) -> None:
        self._bit_fall = c
        self._frame.final_bit_fall = c
        self._sample_at = c + SAMPLE_NOM
        self._timeout_at = c + FRAME_GAP
        idx = len(self._bits)
        if idx % 10 == 9 and self._should_assert_ack(idx // 10):
            # Follower asserted bit: pull low from the next cycle until 1.5 ms (Figure 5).
            self.low = True
            self._ack_release_at = c + FOLLOWER_RELEASE_NOM - 1

    def _dest(self) -> Optional[int]:
        if len(self._bits) >= 8:
            return int("".join(map(str, self._bits[4:8])), 2)
        return None

    def _should_assert_ack(self, block: int) -> bool:
        if not self.online or self._closed:
            return False
        dest = self._dest()
        if dest == BROADCAST:
            return block in self.reject_blocks
        return dest == self.address and block not in self.nack_blocks

    def _line_rise(self, c: int) -> None:
        if self._st == "start_low":
            low = c - self._t_start
            if START_LOW_MIN <= low <= START_LOW_MAX:
                self._st = "start_high"
                self._timeout_at = self._t_start + START_PER_MAX + 1
            else:
                self._v(c, "line.start_low", f"start bit low {low} cycles, spec {START_LOW_MIN}..{START_LOW_MAX}; ignored")
                self._st = "idle"
                self._timeout_at = INF

    def _follower_sample(self, t: int, line: int) -> None:
        if self._st != "bits":
            return
        self._bits.append(line)
        idx = len(self._bits) - 1
        if idx % 10 == 9:
            blk = self._bits[idx - 9:idx + 1]
            byte = int("".join(map(str, blk[:8])), 2)
            eom, ack = blk[8], blk[9]
            dest = int("".join(map(str, self._bits[4:8])), 2)
            acked = (ack == 1) if dest == BROADCAST else (ack == 0)
            if not self._closed:
                self._frame.blocks.append(Block(byte, eom, ack, acked))
                if len(self._frame.blocks) > MAX_BLOCKS:
                    self._v(t, "line.length", f"frame longer than {MAX_BLOCKS} blocks")
                if not acked:
                    self._closed = True
                    self._frame.end_reason = "nack"
                elif eom:
                    self._closed = True
                    self._frame.end_reason = "eom"

    def _follower_timeout(self, t: int) -> None:
        if self._st == "start_low":
            self._v(t, "line.start_low", f"line low for more than {START_LOW_MAX} cycles (start bit too long)")
            self._st = "idle"
        elif self._st == "start_high":
            self._v(t, "line.start_period", f"no data bit within {START_PER_MAX} cycles of the start bit")
            self._st = "idle"
        elif self._st == "bits":
            f = self._frame
            if not self._closed:
                f.end_reason = "truncated"
                f.partial_bits = self._bits[len(f.blocks) * 10:]
                self._v(t, "line.truncated", f"frame stops after {len(self._bits)} bits without EOM or NACK (no next bit within {FRAME_GAP} cycles)")
            if not f.by_dut:
                self._last_frame_by_dut = False
            self._st = "idle"
        self._timeout_at = INF

    # ================================================================== DUT monitor
    def _dut_edge(self, c: int, low: bool, line: int) -> None:
        if low:
            self._dut_fall_edge(c)
        else:
            self._dut_rise_edge(c)

    def _sft_requirement(self) -> tuple:
        if self._last_frame_by_dut is None:
            return SFT_NEW_INITIATOR
        if not self._last_frame_by_dut:
            return SFT_NEW_INITIATOR
        return SFT_SAME_INITIATOR if self._last_frame_ok else SFT_RETRY

    def _dut_fall_edge(self, c: int) -> None:
        df = self._df
        if df is None:
            # Start bit of a new frame.
            if self._line == 0:
                self._v(c, "dut.sft", "DUT starts a start bit while the line is already low (busy)")
            ref = self._last_fall if self._last_fall is not None and self._last_fall < c else self._t0
            lo, hi = self._sft_requirement()
            sft = c - ref
            df = DutFrame(start=c, sft=sft, sft_needed=lo * BIT_PER_NOM)
            if sft < lo * BIT_PER_NOM:
                self._v(c, "dut.sft", f"signal free time {sft} cycles ({sft / BIT_PER_NOM:.2f} bit periods) "
                                      f"< {lo} bit periods required (CEC Table 4)")
            elif sft >= hi * BIT_PER_NOM and self._last_frame_by_dut is not None:
                self.notes.append(f"cycle {c}: signal free time {sft / BIT_PER_NOM:.2f} bit periods, "
                                  f"above the < {hi} of the Table 4 row that applies (advisory)")
            self._df = df
            self.dut_frames.append(df)
            self._dut_fall = c
            self._d_timeout_at = c + START_PER_MAX + 1
            return
        # A data bit.
        if df.stop_at >= 0 and len(df.falls) > df.stop_at:
            self._v(c, "dut.must_stop", f"DUT sends bit {len(df.falls)} after it had to stop ({df.stop_cause} at bit {df.stop_at})")
        if not df.falls:
            per = c - df.start
            df.start_period = per
            if not START_PER_MIN <= per <= START_PER_MAX:
                self._v(c, "dut.start_period", f"start bit period {per} cycles, spec {START_PER_MIN}..{START_PER_MAX}")
        else:
            per = c - self._dut_fall
            if not BIT_PER_MIN <= per <= BIT_PER_MAX:
                self._v(c, "dut.bit_period", f"bit {len(df.falls) - 1} period {per} cycles, spec {BIT_PER_MIN}..{BIT_PER_MAX}")
        df.falls.append(c)
        self._dut_fall = c
        self._d_sample_at = c + SAMPLE_NOM
        self._d_timeout_at = c + FRAME_GAP

    def _dut_rise_edge(self, c: int) -> None:
        df = self._df
        if df is None:
            return
        low = c - self._dut_fall
        if not df.falls:
            df.start_low = low
            if not START_LOW_MIN <= low <= START_LOW_MAX:
                self._v(c, "dut.start_low", f"start bit low {low} cycles, spec {START_LOW_MIN}..{START_LOW_MAX}")
            return
        idx = len(df.falls) - 1
        if ONE_LOW_MIN <= low <= ONE_LOW_MAX:
            bit = 1
        elif ZERO_LOW_MIN <= low <= ZERO_LOW_MAX:
            bit = 0
        else:
            bit = 1 if low < (ONE_LOW_MAX + ZERO_LOW_MIN) // 2 else 0
            self._v(c, "dut.bit_low", f"bit {idx} low {low} cycles: neither a 1 ({ONE_LOW_MIN}..{ONE_LOW_MAX}) "
                                      f"nor a 0 ({ZERO_LOW_MIN}..{ZERO_LOW_MAX})")
        if idx % 10 == 9 and bit != 1:
            self._v(c, "dut.ack_release", f"block {idx // 10} ACK bit: DUT holds the line {low} cycles; "
                                          f"the initiator must send ACK as a 1 (release by {ONE_LOW_MAX})")
        while len(df.bits) < idx:
            df.bits.append(1)
        df.bits.append(bit)

    def _dut_sample(self, t: int, line: int) -> None:
        df = self._df
        if df is None or not df.falls:
            return
        idx = len(df.falls) - 1
        if self._dut_low:
            # Still low at the sample point: a 0 (rise not yet seen). Record the bit as 0 so far.
            while len(df.bits) < idx:
                df.bits.append(1)
            sent = 0
        else:
            sent = df.bits[idx] if idx < len(df.bits) else 1
        df.reads.append(line)
        if df.stop_at >= 0:
            return
        pos = idx % 10
        if pos == 9:
            dest = (df.data[0] & 0xF) if df.data else 0
            acked = (line == 1) if dest == BROADCAST else (line == 0)
            eom = df.bits[idx - 1] if idx >= 1 else 0
            if not acked:
                df.stop_cause, df.stop_at = "nack", idx
                df.expected_status = STATUS_NACK_LAST if eom else STATUS_NACK_MID
            elif eom:
                df.stop_cause, df.stop_at = "eom", idx
                df.expected_status = STATUS_DONE
        elif sent == 1 and line == 0:
            if pos == 8:
                df.stop_cause, df.stop_at = "eom_lost", idx
                df.expected_status = STATUS_EOM_LOST if df.bits[idx] == 1 else STATUS_LOST
            else:
                df.stop_cause, df.stop_at = "lost", idx
                df.expected_status = STATUS_LOST
                if idx >= 4:
                    self.notes.append(f"cycle {t}: DUT reads 0 for a 1 at block {idx // 10} bit {pos} "
                                      f"(after the initiator address bits: a bus error, not arbitration)")

    def _dut_timeout(self, t: int) -> None:
        df = self._df
        if df is None:
            return
        df.end = t
        n = len(df.falls)
        if n == 0:
            self._v(t, "dut.start_period", "start bit with no data bit after it")
        elif df.stop_at < 0:
            self._v(t, "dut.truncated", f"DUT stops after {n} bits with no cause (no EOM=1 acknowledged, NACK or lost bit)")
        elif n - 1 != df.stop_at:
            pass  # reported on the extra fall
        self._last_frame_by_dut = True
        self._last_frame_ok = df.stop_cause == "eom"
        if df.stop_cause in ("lost", "eom_lost"):
            # The winner's frame is the previous frame for the next attempt.
            self._last_frame_by_dut = False
        self._df = None


class CecInitiator:
    """Reference initiator written from the spec, at nominal timing unless told otherwise.

    ``observe(c, line)`` then read ``low`` (in force from ``c + 1``). ``result`` becomes one of
    the status codes (STATUS_DONE, STATUS_LOST, STATUS_NACK_MID, STATUS_NACK_LAST,
    STATUS_EOM_LOST). Start: at ``start_at``, or one cycle after it sees the line fall
    (``start_on_line_fall``, a second initiator that began its start bit at the same moment),
    or after the line has been free for ``sft_periods`` bit periods.
    """

    def __init__(self, message: Sequence[int], *, start_at: Optional[int] = None,
                 start_on_line_fall: bool = False, sft_periods: float = 7,
                 start_low: int = START_LOW_NOM, start_period: int = START_PER_NOM,
                 one_low: int = ONE_LOW_NOM, zero_low: int = ZERO_LOW_NOM,
                 bit_period: int = BIT_PER_NOM, sample: int = SAMPLE_NOM,
                 ack_low: Optional[int] = None, force_eom: Optional[Dict[int, int]] = None,
                 ignore_nack: bool = False, ignore_loss: bool = False, name: str = "initiator"):
        assert 1 <= len(message) <= MAX_BLOCKS
        self.msg = list(message)
        self.name = name
        self.start_at = start_at
        self.start_on_line_fall = start_on_line_fall
        self.sft = int(round(sft_periods * BIT_PER_NOM))
        self.start_low, self.start_period = start_low, start_period
        self.one_low, self.zero_low = one_low, zero_low
        self.bit_period, self.sample = bit_period, sample
        self.ack_low = one_low if ack_low is None else ack_low
        self.ignore_nack, self.ignore_loss = ignore_nack, ignore_loss
        force_eom = force_eom or {}
        self.bits: List[int] = []
        for i, b in enumerate(self.msg):
            eom = force_eom.get(i, 1 if i == len(self.msg) - 1 else 0)
            self.bits += [(b >> (7 - k)) & 1 for k in range(8)] + [eom, 1]
        self.low = False
        self.result: Optional[int] = None
        self.start_cycle: Optional[int] = None   # cycle of the start bit's falling edge
        self.lost_at: Optional[int] = None
        self._st = "wait"
        self._free_since: Optional[int] = None
        self._line = 1
        self._i = -1                # current bit index (-1 = start bit)
        self._fall = 0
        # Actions happen in observe(t) and take effect at t + 1, so an edge wanted at cycle E is
        # scheduled at E - 1. Samples read the line at the sample cycle itself.
        self._rel_at = INF
        self._next_at = INF
        self._samp_at = INF
        self.wake = INF if start_at is None else start_at - 1

    def _fall_now(self, c: int, low_len: int, period: int) -> None:
        f = c + 1
        self._fall = f
        self.low = True
        self._rel_at = f + low_len - 1
        self._next_at = f + period - 1
        self._samp_at = f + self.sample if self._i >= 0 else INF

    def _finish(self, result: int) -> None:
        if self.result is None:
            self.result = result
        self._st = "done"
        self._next_at = self._samp_at = INF

    def observe(self, c: int, line: int) -> None:
        if self._st == "wait":
            if line == 0:
                self._free_since = None
            elif self._free_since is None:
                self._free_since = c
            if self.start_at is not None:
                go = c >= self.start_at - 1
            elif self.start_on_line_fall:
                go = line == 0 and self._line == 1
            else:
                go = self._free_since is not None and c + 1 - self._free_since >= self.sft
            if go:
                self._st = "bits"
                self.start_cycle = c + 1
                self._fall_now(c, self.start_low, self.start_period)
        else:
            if c == self._samp_at:
                self._samp_at = INF
                self._sample(c, line)
            if c == self._rel_at:
                self._rel_at = INF
                self.low = False
            if c == self._next_at and self._st == "bits":
                self._next_at = INF
                self._i += 1
                if self._i >= len(self.bits):
                    self._finish(STATUS_DONE)
                else:
                    bit = self.bits[self._i]
                    low = self.ack_low if self._i % 10 == 9 else (self.one_low if bit else self.zero_low)
                    self._fall_now(c, low, self.bit_period)
        self._line = line
        w = [self._rel_at, self._next_at, self._samp_at]
        if self._st == "wait" and self.start_at is None and not self.start_on_line_fall \
                and self._free_since is not None:
            w.append(self._free_since + self.sft - 1)
        if self._st == "wait" and self.start_at is not None:
            w.append(self.start_at - 1)
        self.wake = max(min(w), c + 1) if min(w) < INF else INF

    def _sample(self, c: int, line: int) -> None:
        i = self._i
        bit = self.bits[i]
        pos = i % 10
        if pos == 9:
            dest = self.msg[0] & 0xF
            acked = (line == 1) if dest == BROADCAST else (line == 0)
            last = self.bits[i - 1] == 1
            if not acked and not self.ignore_nack:
                self._finish(STATUS_NACK_LAST if last else STATUS_NACK_MID)
            elif last and acked and i == len(self.bits) - 1:
                self._finish(STATUS_DONE)
        elif bit == 1 and line == 0:
            if self.lost_at is None:
                self.lost_at = i
            if not self.ignore_loss:
                self._finish(STATUS_EOM_LOST if pos == 8 else STATUS_LOST)


def run_bus(dut, others: Sequence, checker: CecChecker, until: int,
            trace: Optional[list] = None, start: int = 0) -> int:
    """Event-driven wired-AND bus for the self-test. ``dut`` and ``others`` are CecInitiator-like
    agents (``low``, ``wake``, ``observe(c, line)``); the checker is told which pull-down is
    the DUT's. ``trace`` collects (cycle, line, dut_low, follower_low) at every change.
    Returns the last cycle simulated."""
    agents = [a for a in [dut, *others] if a is not None]
    c = start
    last = None
    while c < until:
        dut_low = bool(dut.low) if dut is not None else False
        line = 0 if (dut_low or checker.low or any(a.low for a in others)) else 1
        if trace is not None and (line, dut_low, checker.low) != last:
            last = (line, dut_low, checker.low)
            trace.append((c, line, dut_low, checker.low))
        before = [a.low for a in agents] + [checker.low]
        for a in agents:
            a.observe(c, line)
        checker.observe(c, dut_low, line)
        after = [a.low for a in agents] + [checker.low]
        if before != after:
            c += 1
        else:
            nxt = min([a.wake for a in agents] + [checker.wake, until])
            c = max(c + 1, nxt)
    checker.finish(c)
    return c
