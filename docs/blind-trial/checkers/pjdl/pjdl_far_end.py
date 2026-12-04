"""Independent PJDL mode-1 far end (receiver + synchronous responder), written from the PJDL v5.0
specification only (PJON project, src/strategies/SoftwareBitBang/specification/).

The model sees one thing: the level of the single-wire bus, once per chip cycle (50 MHz, 20 ns).
It drives the bus high only while it sends its synchronous response; otherwise it is released and
the pull-down holds the line low. `step(t, bus)` is called once per cycle with the bus level of
cycle `t` and returns 1 if the far end drives the bus high in the next cycle.

Every check failure is appended to `violations` as `(cycle, message)`.

All times are in chip cycles. Mode 1 (spec table, microseconds) and the tolerances the spec gives
("exclusive acceptable tolerance"):

    sync pad bit   110 us  -5/+17  ->  5500 cycles, accepted 5250 .. 6350
    data bit        44 us  -5/+17  ->  2200 cycles, accepted 1950 .. 3050
    keep-busy bit   11 us  -5/+10  ->   550 cycles, accepted  300 .. 1050
    preamble      <= 11000 us (100 pad bits)  ->  first pad high accepted 5250 .. 550000
    latency         13 us          ->   650 cycles
    response timeout 20 us * length + latency
"""
from __future__ import annotations

from collections import deque
from typing import Callable, Deque, Dict, List, Optional, Tuple

US = 50  # cycles per microsecond at 50 MHz

PAD = 110 * US
BIT = 44 * US
KEEP_BUSY = 11 * US
LATENCY = 13 * US

PAD_MIN, PAD_MAX = PAD - 5 * US, PAD + 17 * US
BIT_MIN, BIT_MAX = BIT - 5 * US, BIT + 17 * US
EARLY, LATE = 5 * US, 17 * US  # tolerance of one data-bit boundary
KB_MIN, KB_MAX = KEEP_BUSY - 5 * US, KEEP_BUSY + 10 * US
PREAMBLE_MAX = 100 * PAD

# The sender may start only after the medium has been free for one byte (sync pad + pad low bit
# + 8 data bits) plus the latency. The spec adds a small random time on top; it has no lower
# bound, so it is not checked.
BYTE_TIME = PAD + 9 * BIT
MEDIUM_FREE = BYTE_TIME + LATENCY

# Longest low gap accepted between two keep-busy pulses (and between the end of the frame and
# the first pulse) while the sender keeps the line busy. The spec does not give a number; PJON's
# loop pulses back to back (a few us apart). We take the latency (13 us). See CHECKER_NOTES.md.
KB_GAP_MAX = LATENCY

PJON_ACK = 0x06
PJON_NAK = 0x15


def response_timeout(n: int) -> int:
    """Spec: response timeout = 20 us * frame length + latency."""
    return 20 * US * n + LATENCY


class FrameExpectation:
    """What the test tells the far end about the next frame: how many bytes (a PJON receiver
    knows the length from the packet header), optionally the bytes themselves, and how to answer.

    response: None = stay silent; otherwise the byte to send (0x06 ACK, 0x15 NAK, any byte).
    after_pulses: answer after the falling edge of this keep-busy pulse (PJON's own receiver
        waits for one pulse); 0 = answer right after the end of the frame.
    delay: cycles between that falling edge and the first rise of the response.
    sender_listens: False when the sender asked for no synchronous response; then the line must
        simply stay free after the frame (no keep-busy pulses).
    """

    def __init__(self, n: int, data: Optional[List[int]] = None, response: Optional[int] = None,
                 after_pulses: int = 1, delay: int = 40, sender_listens: bool = True):
        self.n = n
        self.sender_listens = sender_listens
        self.data = list(data) if data is not None else None
        self.response = response
        self.after_pulses = after_pulses
        self.delay = delay


class PjdlFarEnd:
    def __init__(self, tolerate_glitches: bool = False,
                 on_event: Optional[Callable[[str, int, int], None]] = None,
                 strict_preamble: bool = False):
        self.t = -1
        self.bus = 0
        self.drive = 0
        self.violations: List[Tuple[int, str]] = []
        self.notes: List[Tuple[int, str]] = []
        self.frames: List[Dict] = []
        self.glitches: List[Tuple[int, int]] = []
        self.plan: Deque[FrameExpectation] = deque()
        self.tolerate_glitches = tolerate_glitches
        self.strict_preamble = strict_preamble
        self.on_event = on_event or (lambda kind, idx, t: None)
        self.edges: List[Tuple[int, int]] = []
        self.last_fall = 0  # cycle of the last 1 -> 0 edge (bus low from then on)
        self.idle = True
        self._gen = self._run()
        next(self._gen)

    # ---------------------------------------------------------------- driver interface
    def expect(self, exp: FrameExpectation) -> None:
        self.plan.append(exp)

    def step(self, t: int, bus: int) -> int:
        bus &= 1
        if t > 0 and bus != self.bus:
            self.edges.append((t, bus))
            if bus == 0:
                self.last_fall = t
            if len(self.edges) > 4096:
                del self.edges[:2048]
        self.t, self.bus = t, bus
        self._gen.send(bus)
        return self.drive

    def fail(self, msg: str, t: Optional[int] = None) -> None:
        self.violations.append((self.t if t is None else t, msg))

    def note(self, msg: str, t: Optional[int] = None) -> None:
        self.notes.append((self.t if t is None else t, msg))

    # ---------------------------------------------------------------- generator helpers
    def _wait(self, level: int, deadline: Optional[int] = None):
        """Advance until the bus is at `level`. Returns (cycle, True), or (cycle, False) at the
        deadline. The current sample counts."""
        while True:
            if self.bus == level:
                return self.t, True
            if deadline is not None and self.t >= deadline:
                return self.t, False
            yield

    def _until(self, t_target: int):
        while self.t < t_target:
            yield

    def _drive_for(self, level: int, cycles: int, watch: bool):
        """Drive `level` for `cycles` cycles (the bus follows one cycle later). With `watch`,
        a high bus while we hold it low means the other side drives: report once."""
        self.drive = level
        reported = False
        for _ in range(cycles):
            yield
            if watch and level == 0 and self.bus == 1 and not reported:
                self.fail("bus high while the far end sends its response (the transmitter drives "
                          "the line during the synchronous response)")
                reported = True

    # ---------------------------------------------------------------- main process
    def _run(self):
        yield
        while True:
            self.idle = True
            t_rise, _ = yield from self._wait(1)
            self.idle = False
            free = t_rise - self.last_fall
            t_fall, ok = yield from self._wait(0, t_rise + PREAMBLE_MAX + 1)
            if not ok:
                self.fail(f"bus high for more than {PREAMBLE_MAX} cycles (longer than the "
                          f"longest preamble) from cycle {t_rise}")
                yield from self._wait(0)
                continue
            hi = t_fall - t_rise
            if hi < PAD_MIN:
                self.glitches.append((t_rise, hi))
                if not self.tolerate_glitches:
                    self.fail(f"high pulse of {hi} cycles while idle (not a sync pad, not inside "
                              f"a frame or response window)", t_rise)
                continue
            yield from self._frame(t_rise, t_fall, free)

    def _frame(self, t0: int, f1: int, free: int):
        exp = self.plan.popleft() if self.plan else None
        if exp is None:
            self.fail("frame started but the test expected none", t0)
            exp = FrameExpectation(n=0)
        idx = len(self.frames)
        fr: Dict = {"t0": t0, "bytes": [], "pads": [], "end": None, "response": None,
                    "response_at": None, "pulses": [], "medium_free": free}
        self.frames.append(fr)
        self.on_event("frame_start", idx, t0)
        if free < MEDIUM_FREE:
            self.fail(f"frame started after the medium was free for only {free} cycles "
                      f"(spec: one byte + latency = {MEDIUM_FREE} cycles)", t0)

        # Frame initializer: 3 sync pads. The first may be stretched into a preamble.
        hi = f1 - t0
        fr["pads"].append(("init1", t0, hi))
        if hi > PAD_MAX:
            if self.strict_preamble:
                self.fail(f"first initializer pad high {hi} cycles (pad accepted {PAD_MIN}.."
                          f"{PAD_MAX}; preamble not allowed in this test)", t0)
            else:
                self.note(f"extended preamble: first pad high {hi} cycles", t0)
        F = f1
        for k in (2, 3):
            ok = yield from self._pad_low_then_pad(F, f"initializer pad {k - 1}", fr, f"init{k}")
            if ok is None:
                yield from self._abort_frame(fr)
                return
            F = ok
        # Pad low bit of the third initializer pad, then byte 0's sync pad.
        t_r, ok = yield from self._wait(1, F + BIT_MAX)
        low = t_r - F
        if not ok:
            self.fail(f"no sync pad for byte 0 within {BIT_MAX} cycles after the frame "
                      f"initializer (low {low} cycles)", F)
            yield from self._abort_frame(fr)
            return
        if low < BIT_MIN:
            self.fail(f"pad low bit of initializer pad 3 lasts {low} cycles (accepted "
                      f"{BIT_MIN}..{BIT_MAX})", F)
        pad_ref = t_r
        prior = None

        rose = True      # pad_ref is a rising edge (not the end of a byte whose bit 7 ran into it)
        late = 0         # how far after the end of the previous byte that rise came
        prev_end = pad_ref
        while True:
            k = len(fr["bytes"])
            self.on_event("pad", k, pad_ref)
            t_f, ok = yield from self._wait(0, pad_ref + PAD_MAX + 1)
            ph = t_f - pad_ref
            if ok and rose and k >= 1 and ph <= KB_MAX:
                # a keep-busy pulse, not a sync pad: the sender ended the frame early
                self.fail(f"frame ended after {k} bytes, expected {exp.n} (the next high is a "
                          f"{ph}-cycle pulse, not a sync pad)", prev_end)
                end, prior = prev_end, (pad_ref, t_f)
                break
            if late > LATE:
                self.fail(f"sync pad of byte {k} starts {late} cycles after the end of byte "
                          f"{k - 1} (accepted -{EARLY}/+{LATE}: a stretched bit)", pad_ref)
            if not ok:
                self.fail(f"sync pad of byte {k} high for more than {PAD_MAX} cycles", pad_ref)
                t_f, _ = yield from self._wait(0)
                ph = t_f - pad_ref
            elif ph < PAD_MIN:
                self.fail(f"sync pad of byte {k} high {ph} cycles (accepted {PAD_MIN}..{PAD_MAX})",
                          pad_ref)
            fr["pads"].append((f"byte{k}", pad_ref, ph))
            F = t_f
            seq = [0]
            yield from self._until(F + BIT // 2)
            if self.bus:
                self.fail(f"pad low bit of byte {k} reads 1 at its centre", self.t)
            val = 0
            for i in range(8):
                yield from self._until(F + BIT * (i + 1) + BIT // 2)
                seq.append(self.bus)
                val |= self.bus << i
            E = F + 9 * BIT
            yield from self._until(E - EARLY)
            E_est = self._check_byte_edges(k, F, E, seq)
            fr["bytes"].append(val)
            b7 = seq[8]
            more = len(fr["bytes"]) < exp.n
            # Boundary at the end of the byte: either the next sync pad or the end of the frame.
            # After the last expected byte with bit 7 = 0 the end is invisible (the line just
            # stays low), and the sender's first keep-busy pulse may come within LATE: do not
            # wait for a pad there.
            if b7 == 0 and not more:
                end = E_est
                break
            t_e, edge = yield from self._wait(1 - b7, max(E, E_est) + LATE)
            if b7 == 1:
                if not edge:
                    # bit 7 runs into the next sync pad: time the pad from the end of the byte
                    pad_ref, rose, late = E_est, False, 0
                    continue
                if not more:
                    end = t_e
                    break
                # bit 7 ended: a sync pad right after it is accepted after a 0 of at most LATE
                prev_end = t_e
                t_r, ok = yield from self._wait(1, t_e + 100 * BIT)
            else:
                prev_end = E_est
                if edge:
                    pad_ref, rose, late = t_e, True, max(0, t_e - E)
                    continue
                t_r, ok = yield from self._wait(1, E + 100 * BIT)
            if ok:
                pad_ref, rose, late = t_r, True, t_r - prev_end
                continue
            end = prev_end
            self.fail(f"frame ended after {len(fr['bytes'])} bytes, expected {exp.n}", end)
            break

        fr["end"] = end
        n_rx = len(fr["bytes"])
        if n_rx > exp.n:
            self.fail(f"frame has {n_rx} bytes, expected {exp.n}", end)
        if exp.data is not None and fr["bytes"] != exp.data:
            self.fail(f"decoded bytes {[hex(b) for b in fr['bytes']]} != expected "
                      f"{[hex(b) for b in exp.data]}", end)
        self.on_event("frame_end", idx, end)
        yield from self._response_phase(fr, exp, end, n_rx, prior)
        fr["done"] = self.t
        self.on_event("done", idx, self.t)

    def _pad_low_then_pad(self, F: int, what: str, fr: Dict, name: str):
        t_r, ok = yield from self._wait(1, F + BIT_MAX)
        low = t_r - F
        if not ok:
            self.fail(f"{what}: pad low bit longer than {BIT_MAX} cycles (no next initializer pad)", F)
            return None
        if low < BIT_MIN:
            self.fail(f"{what}: pad low bit {low} cycles (accepted {BIT_MIN}..{BIT_MAX})", F)
        t_f, ok = yield from self._wait(0, t_r + PAD_MAX + 1)
        hi = t_f - t_r
        if not ok:
            self.fail(f"{name}: sync pad high more than {PAD_MAX} cycles", t_r)
            t_f, _ = yield from self._wait(0)
        elif hi < PAD_MIN:
            self.fail(f"{name}: sync pad high {hi} cycles (accepted {PAD_MIN}..{PAD_MAX})", t_r)
        fr["pads"].append((name, t_r, t_f - t_r))
        return t_f

    def _abort_frame(self, fr: Dict):
        # resynchronise: wait for the line to stay low for a whole byte
        while True:
            yield from self._wait(0)
            start = self.t
            t, rose = yield from self._wait(1, start + BYTE_TIME)
            if not rose:
                break
        fr["end"] = self.t
        fr["done"] = self.t
        self.on_event("done", len(self.frames) - 1, self.t)

    def _check_byte_edges(self, k: int, F: int, E: int, seq: List[int]) -> int:
        """Every edge inside the byte (after the pad's falling edge F, up to E - EARLY) must sit on
        a bit boundary F + BIT*j (j = 1..8), within -EARLY/+LATE, and match the sampled bits."""
        seen = set()
        last = None
        for (t, lvl) in self.edges:
            if t <= F or t > E - EARLY:
                continue
            j = int(round((t - F) / BIT))
            off = t - (F + BIT * j)
            if not 1 <= j <= 8 or not -EARLY <= off <= LATE:
                self.fail(f"byte {k}: edge to {lvl} at offset {t - F} from the pad's falling edge "
                          f"is off the {BIT}-cycle bit grid (tolerance -{EARLY}/+{LATE})", t)
                continue
            if seq[j - 1] == seq[j] or seq[j] != lvl or j in seen:
                self.fail(f"byte {k}: unexpected edge to {lvl} at bit boundary {j} "
                          f"(bit levels {seq})", t)
                continue
            seen.add(j)
            last = (t, j)
        for j in range(1, 9):
            if seq[j - 1] != seq[j] and j not in seen:
                self.fail(f"byte {k}: no edge at bit boundary {j} within -{EARLY}/+{LATE} "
                          f"(bit levels {seq})", F + BIT * j)
        # End of the byte, extrapolated from the sender's own bit rate (last on-grid edge), so a
        # sync pad merged with a 1 in bit 7 is timed from where the sender's byte really ends.
        if last is None:
            return E
        return F + (9 * (last[0] - F) + last[1] // 2) // last[1]

    def _response_phase(self, fr: Dict, exp: FrameExpectation, end: int, n: int, prior=None):
        timeout_end = end + response_timeout(n)
        hard_stop = end + 10 * response_timeout(n) + 100 * BIT
        last_fall = end
        pulses = 0
        if not exp.sender_listens:
            if exp.response is not None:
                self.fail("test error: a response was planned for a frame without a response window")
            return
        if prior is not None:  # a keep-busy pulse already consumed while looking for a pad
            fr["pulses"].append((prior[0], prior[1] - prior[0]))
            last_fall, pulses = prior[1], 1
        if exp.response is not None and exp.after_pulses == 0:
            yield from self._until(end + exp.delay)
            yield from self._send_response(fr, exp.response)
            return
        while True:
            t_r, ok = yield from self._wait(1, last_fall + KB_GAP_MAX)
            if not ok:
                break
            if t_r > hard_stop:
                self.fail("transmitter keeps pulsing the line far beyond the response timeout",
                          t_r)
                break
            t_f, ok = yield from self._wait(0, t_r + KB_MAX + 1)
            w = t_f - t_r
            if not ok:
                self.fail(f"keep-busy pulse {pulses + 1} high more than {KB_MAX} cycles "
                          f"(accepted {KB_MIN}..{KB_MAX})", t_r)
                t_f, _ = yield from self._wait(0)
            elif w < KB_MIN:
                self.fail(f"keep-busy pulse {pulses + 1} high {w} cycles (accepted "
                          f"{KB_MIN}..{KB_MAX})", t_r)
            pulses += 1
            fr["pulses"].append((t_r, t_f - t_r))
            last_fall = t_f
            if exp.response is not None and pulses == exp.after_pulses:
                yield from self._until(t_f + exp.delay)
                yield from self._send_response(fr, exp.response)
                return
        # the sender stopped keeping the line busy at last_fall
        if last_fall + KB_GAP_MAX < timeout_end:
            self.fail(f"sender stopped keeping the line busy (last activity at cycle {last_fall}) "
                      f"before the response timeout of 20 us * {n} + 13 us "
                      f"(ends at cycle {timeout_end})", last_fall)
        if last_fall > end + 2 * response_timeout(n) + BIT:
            self.note(f"sender kept the line busy until cycle {last_fall}, more than twice the "
                      f"response timeout", last_fall)
        if exp.response is not None:
            self.fail(f"sender gave up after {pulses} keep-busy pulses, before the far end "
                      f"answered (it answers after pulse {exp.after_pulses})", last_fall)

    def _send_response(self, fr: Dict, byte: int):
        if self.bus:
            self.fail("bus already high when the far end starts its response")
        fr["response"] = byte
        fr["response_at"] = self.t + 1
        for lvl, dur in ((1, PAD), (0, BIT), (1, PAD), (0, BIT)):
            yield from self._drive_for(lvl, dur, watch=True)
        for i in range(8):
            yield from self._drive_for((byte >> i) & 1, BIT, watch=True)
        self.drive = 0
        fr["response_end"] = self.t + 1
        # one more cycle so that our own release is not taken for activity
        yield


class BusMonitor:
    """Electrical rules seen from outside: nobody drives against the chip's push-pull driver,
    and the program leaves the other bidirectional pads alone."""

    def __init__(self, bus_bit: int = 0):
        self.bit = bus_bit
        self.violations: List[Tuple[int, str]] = []
        self._contention = False
        self._other = False

    def check(self, cycle: int, uio_out: int, uio_oe: int, others_high: int) -> int:
        chip_oe = (uio_oe >> self.bit) & 1
        chip_hi = chip_oe & (uio_out >> self.bit)
        if chip_oe and others_high:
            if not self._contention:
                self.violations.append((cycle, f"contention: chip drives uio[{self.bit}] "
                                               f"(out={(uio_out >> self.bit) & 1}) while another "
                                               f"node drives it high"))
            self._contention = True
        else:
            self._contention = False
        if (uio_oe & ~(1 << self.bit) & 0xFF) and not self._other:
            self.violations.append((cycle, f"uio_oe = 0x{uio_oe:02x}: program drives a pad other "
                                           f"than uio[{self.bit}]"))
            self._other = True
        return 1 if (chip_hi or others_high) else 0
