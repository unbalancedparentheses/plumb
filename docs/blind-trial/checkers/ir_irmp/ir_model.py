"""Independent IR remote-control receiver model and reference transmitter (blind-trial checker).

Written from public protocol descriptions only (see CHECKER_NOTES.md for sources):
NEC (+ repeat code, extended 16-bit address), Samsung32, Sony SIRC 12/15/20, Philips RC-5 (+ RC-5X).

Two pins are checked, both sampled once per chip clock (50 MHz, 20 ns):
  * the demodulated pin, as a TSOP-style receiver outputs it: LOW = mark (carrier burst), HIGH = space;
  * the carrier pin for an IR LED: HIGH = LED on.

A trace is a list of change points `(cycle, demod, carrier)`: the levels hold from `cycle` until the
next change point; `end` is the first cycle after the trace. Every violation is reported with the
cycle number at which it was seen.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

CLK_HZ = 50_000_000

# ---------------------------------------------------------------------------------------------
# Nominal values (microseconds, hertz), from the public specifications.
# ---------------------------------------------------------------------------------------------
NEC_UNIT = 562.5           # 1/2 of the 1.125 ms "0" bit; 560 us burst on SB-Projects
NEC_LEAD_MARK = 16 * NEC_UNIT   # 9 ms AGC burst
NEC_LEAD_SPACE = 8 * NEC_UNIT   # 4.5 ms
NEC_REP_SPACE = 4 * NEC_UNIT    # 2.25 ms (repeat code)
NEC_ONE_SPACE = 3 * NEC_UNIT    # 1.6875 ms (bit time 2.25 ms)
NEC_PERIOD = 108_000.0          # frame / repeat period, start to start (uPD6121; SB-Projects: ~110 ms)

SAM_LEAD_MARK = 8 * NEC_UNIT    # 4.5 ms
SAM_LEAD_SPACE = 8 * NEC_UNIT   # 4.5 ms
SAM_PERIOD = 108_000.0

SIRC_UNIT = 600.0
SIRC_LEAD_MARK = 4 * SIRC_UNIT  # 2.4 ms
SIRC_PERIOD = 45_000.0          # start to start while a key is held

RC5_HALF = 889.0                # 1.778 ms bit / 2 (64 cycles of 36 kHz per bit)
RC5_PERIOD = 113_778.0          # 64 bit times; "114 ms"

CARRIER_HZ = {"NEC": 38_000.0, "SAMSUNG32": 38_000.0, "SIRC": 40_000.0, "RC5": 36_000.0}

# ---------------------------------------------------------------------------------------------
# Tolerances (see CHECKER_NOTES.md for the reasoning).
# ---------------------------------------------------------------------------------------------
TOL_DURATION = 0.05        # every mark / space within +-5 % of its nominal length
TOL_PERIOD = 0.05          # repeat period (start to start) within +-5 %
TOL_CARRIER_MEAN = 0.05    # mean carrier frequency of each burst within +-5 % of nominal
TOL_CARRIER_ONE = 0.10     # every single carrier period within +-10 % of nominal
DUTY_MIN, DUTY_MAX = 0.20, 0.50   # SB-Projects recommends 1/4 .. 1/3; >50 % never acceptable
FRAME_GAP_US = 8_000.0     # a space longer than any intra-frame space (max 4.5 ms) ends a frame
TAIL_GAP_US = 10_000.0     # SIRC: the receiver waits >= 10 ms before declaring the frame complete


def us(cycles: float, clk_hz: int = CLK_HZ) -> float:
    return cycles * 1e6 / clk_hz


def cyc(micros: float, clk_hz: int = CLK_HZ) -> int:
    return int(round(micros * clk_hz / 1e6))


def near(d_us: float, nominal_us: float, tol: float = TOL_DURATION) -> bool:
    return abs(d_us - nominal_us) <= tol * nominal_us


# ---------------------------------------------------------------------------------------------
# Frames (what the host asks for and what the receiver decodes).
# ---------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class Frame:
    proto: str                   # NEC, NEC_REPEAT, SAMSUNG32, SIRC12, SIRC15, SIRC20, RC5
    fields: Tuple[Tuple[str, int], ...] = ()

    def get(self, k: str) -> int:
        return dict(self.fields)[k]

    def __str__(self) -> str:
        return self.proto + "(" + ", ".join(f"{k}=0x{v:X}" for k, v in self.fields) + ")"


def nec(b0: int, b1: int, b2: int, b3: int, proto: str = "NEC") -> Frame:
    return Frame(proto, (("b0", b0), ("b1", b1), ("b2", b2), ("b3", b3)))


def nec_repeat() -> Frame:
    return Frame("NEC_REPEAT")


def samsung32(b0: int, b1: int, b2: int, b3: int) -> Frame:
    return nec(b0, b1, b2, b3, "SAMSUNG32")


def sirc(nbits: int, cmd: int, addr: int, ext: int = 0) -> Frame:
    f = (("cmd", cmd), ("addr", addr)) + ((("ext", ext),) if nbits == 20 else ())
    return Frame(f"SIRC{nbits}", f)


def rc5(toggle: int, addr: int, cmd7: int) -> Frame:
    """cmd7 0..127; command bit 6 is sent inverted as S2 (RC-5X). cmd7 < 64 is plain RC-5."""
    return Frame("RC5", (("toggle", toggle), ("addr", addr), ("cmd", cmd7)))


def family(proto: str) -> str:
    if proto.startswith("NEC"):
        return "NEC"
    if proto.startswith("SIRC"):
        return "SIRC"
    return proto


def frame_bits(f: Frame) -> List[int]:
    """Wire bit order, from the specifications."""
    p = f.proto
    if p in ("NEC", "SAMSUNG32"):
        return [(f.get(f"b{k}") >> i) & 1 for k in range(4) for i in range(8)]   # LSB first
    if p == "NEC_REPEAT":
        return []
    if p.startswith("SIRC"):
        n = int(p[4:])
        cmd, addr = f.get("cmd"), f.get("addr")
        abits = 8 if n == 15 else 5
        bits = [(cmd >> i) & 1 for i in range(7)] + [(addr >> i) & 1 for i in range(abits)]
        if n == 20:
            bits += [(f.get("ext") >> i) & 1 for i in range(8)]
        return bits
    if p == "RC5":
        cmd = f.get("cmd")
        s2 = 1 - ((cmd >> 6) & 1)
        return ([1, s2, f.get("toggle") & 1] + [(f.get("addr") >> (4 - i)) & 1 for i in range(5)]
                + [(cmd >> (5 - i)) & 1 for i in range(6)])          # MSB first
    raise ValueError(p)


def period_us(proto: str) -> float:
    return {"NEC": NEC_PERIOD, "SAMSUNG32": SAM_PERIOD, "SIRC": SIRC_PERIOD, "RC5": RC5_PERIOD}[family(proto)]


def unit_us(proto: str) -> float:
    return {"NEC": NEC_UNIT, "SAMSUNG32": NEC_UNIT, "SIRC": SIRC_UNIT, "RC5": RC5_HALF}[family(proto)]


# ---------------------------------------------------------------------------------------------
# Reference transmitter (pure Python, from the specs). Used to self-test the receiver.
# ---------------------------------------------------------------------------------------------
def frame_symbols(f: Frame) -> List[Tuple[int, float]]:
    """(is_mark, duration_us) from the frame start to the last mark; RC-5 starts with S1's space half."""
    p, bits, sym = f.proto, frame_bits(f), []
    if p in ("NEC", "NEC_REPEAT", "SAMSUNG32"):
        if p == "SAMSUNG32":
            sym += [(1, SAM_LEAD_MARK), (0, SAM_LEAD_SPACE)]
        else:
            sym += [(1, NEC_LEAD_MARK), (0, NEC_REP_SPACE if p == "NEC_REPEAT" else NEC_LEAD_SPACE)]
        for b in bits:
            sym += [(1, NEC_UNIT), (0, NEC_ONE_SPACE if b else NEC_UNIT)]
        sym.append((1, NEC_UNIT))                     # stop burst
    elif p.startswith("SIRC"):
        sym.append((1, SIRC_LEAD_MARK))
        for b in bits:
            sym += [(0, SIRC_UNIT), (1, 2 * SIRC_UNIT if b else SIRC_UNIT)]
    elif p == "RC5":
        for b in bits:
            sym += [(0, RC5_HALF), (1, RC5_HALF)] if b else [(1, RC5_HALF), (0, RC5_HALF)]
        if sym[-1][0] == 0:
            sym.pop()
    merged: List[Tuple[int, float]] = []
    for lv, d in sym:
        if merged and merged[-1][0] == lv:
            merged[-1] = (lv, merged[-1][1] + d)
        else:
            merged.append((lv, d))
    return merged


def reference_transmit(schedule: Sequence[tuple], end_us: float, clk_hz: int = CLK_HZ,
                       carrier_scale: float = 1.0, duty: float = 1 / 3, time_scale: float = 1.0,
                       start_cycle: int = 0) -> Tuple[List[Tuple[int, int, int]], int]:
    """schedule: (frame start in us, frame). Returns (changes, end_cycle) with ideal timing:
    the demodulated pin low exactly during marks, the carrier `duty` high at the protocol's
    nominal frequency (times `carrier_scale`), each burst starting with a rising carrier edge."""
    level = [(start_cycle, 1, 0)]
    for item in schedule:
        if len(item) == 2:                       # (start_us, Frame)
            t0, f = item
            fam, symbols = family(f.proto), frame_symbols(f)
        else:                                    # (start_us, family, [(is_mark, us), ...]): raw symbols
            t0, fam, symbols = item
        t = t0
        fhz = CARRIER_HZ[fam] * carrier_scale
        tc = clk_hz / fhz
        for lv, d in symbols:
            d *= time_scale
            if lv:
                a, b = start_cycle + cyc(t, clk_hz), start_cycle + cyc(t + d, clk_hz)
                k = 0
                while True:
                    ra = a + int(round(k * tc))
                    if ra >= b:
                        break
                    rb = min(b, a + int(round(k * tc + duty * tc)))
                    level.append((ra, 0, 1))
                    level.append((rb, 0, 0))
                    k += 1
                level.append((b, 1, 0))
            t += d
    level.sort(key=lambda x: x[0])
    out: List[Tuple[int, int, int]] = []
    for c, d, cr in level:              # later entries at the same cycle win
        if out and out[-1][0] == c:
            out[-1] = (c, d, cr)
        else:
            out.append((c, d, cr))
    dedup = [out[0]]
    for e in out[1:]:
        if (e[1], e[2]) != (dedup[-1][1], dedup[-1][2]):
            dedup.append(e)
    return dedup, start_cycle + cyc(end_us, clk_hz)


# ---------------------------------------------------------------------------------------------
# Receiver model.
# ---------------------------------------------------------------------------------------------
@dataclass
class Decoded:
    frame: Optional[Frame]
    start: int                 # cycle of the frame start (leader mark start; RC-5: start of S1)
    first_mark: int
    end: int                   # cycle at which the last mark ends
    marks: List[Tuple[int, int]] = field(default_factory=list)


@dataclass
class Report:
    frames: List[Decoded] = field(default_factory=list)
    violations: List[Tuple[int, str]] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    def fail(self, cycle: int, msg: str) -> None:
        self.violations.append((cycle, msg))

    def decoded(self) -> List[Optional[Frame]]:
        return [d.frame for d in self.frames]

    def summary(self, limit: int = 40) -> str:
        v = sorted(self.violations)
        lines = [f"  cycle {c}: {m}" for c, m in v[:limit]]
        if len(v) > limit:
            lines.append(f"  ... and {len(v) - limit} more")
        return "\n".join(lines)


def runs(changes: Sequence[Tuple[int, int, int]], end: int, idx: int, active: int) -> List[Tuple[int, int]]:
    """[start, stop) intervals in which signal `idx` (1 = demod, 2 = carrier) equals `active`."""
    out, cur = [], None
    for k, ch in enumerate(changes):
        on = ch[idx] == active
        if on and cur is None:
            cur = ch[0]
        elif not on and cur is not None:
            out.append((cur, ch[0]))
            cur = None
    if cur is not None:
        out.append((cur, end))
    return out


class Receiver:
    def __init__(self, clk_hz: int = CLK_HZ):
        self.clk = clk_hz

    def u(self, cycles: float) -> float:
        return us(cycles, self.clk)

    # -- entry point ---------------------------------------------------------------------------
    def decode(self, changes: Sequence[Tuple[int, int, int]], end: int) -> Report:
        rep = Report()
        if not changes:
            rep.fail(0, "empty trace")
            return rep
        marks = runs(changes, end, 1, 0)
        pulses = runs(changes, end, 2, 1)
        groups: List[List[Tuple[int, int]]] = []
        for m in marks:
            if groups and self.u(m[0] - groups[-1][-1][1]) <= FRAME_GAP_US:
                groups[-1].append(m)
            else:
                groups.append([m])
        for g in groups:
            if g[-1][1] >= end:
                rep.fail(g[-1][0], "mark still active at the end of the trace")
                continue
            if self.u(end - g[-1][1]) < TAIL_GAP_US:
                rep.fail(g[-1][1], f"frame not followed by {TAIL_GAP_US / 1000:.0f} ms of space before the trace ends")
            d = self.decode_frame(g, rep)
            rep.frames.append(d)
        self.check_carrier(rep, marks, pulses)
        self.check_periods(rep)
        return rep

    # -- one frame -----------------------------------------------------------------------------
    def decode_frame(self, g: List[Tuple[int, int]], rep: Report) -> Decoded:
        seq: List[Tuple[int, int, float]] = []          # (is_mark, start_cycle, duration_us)
        for i, (a, b) in enumerate(g):
            seq.append((1, a, self.u(b - a)))
            if i + 1 < len(g):
                seq.append((0, b, self.u(g[i + 1][0] - b)))
        lead = seq[0][2]
        a0 = g[0][0]
        dec = Decoded(None, a0, a0, g[-1][1], g)
        if near(lead, NEC_LEAD_MARK):
            dec.frame = self.pulse_distance(seq, rep, "NEC")
        elif near(lead, SAM_LEAD_MARK):
            dec.frame = self.pulse_distance(seq, rep, "SAMSUNG32")
        elif near(lead, SIRC_LEAD_MARK):
            dec.frame = self.sirc(seq, rep)
        elif near(lead, RC5_HALF) or near(lead, 2 * RC5_HALF):
            dec.start = a0 - cyc(RC5_HALF, self.clk)
            dec.frame = self.rc5(seq, rep)
        else:
            rep.fail(a0, f"unknown leader mark of {lead:.1f} us (NEC 9000, Samsung32 4500, SIRC 2400, RC-5 889/1778)")
        return dec

    def pulse_distance(self, seq, rep: Report, proto: str) -> Optional[Frame]:
        ok = True
        lead_space = seq[1][2] if len(seq) > 1 else 0.0
        if proto == "NEC" and near(lead_space, NEC_REP_SPACE):
            if len(seq) != 3:
                rep.fail(seq[0][1], f"NEC repeat code with {len(seq)} symbols, expected mark/space/mark")
                return None
            if not near(seq[2][2], NEC_UNIT):
                rep.fail(seq[2][1], f"NEC repeat stop burst {seq[2][2]:.1f} us, expected {NEC_UNIT} us")
                return None
            return nec_repeat()
        want_space = NEC_LEAD_SPACE if proto == "NEC" else SAM_LEAD_SPACE
        if not near(lead_space, want_space):
            rep.fail(seq[1][1] if len(seq) > 1 else seq[0][1],
                     f"{proto} leader space {lead_space:.1f} us, expected {want_space:.0f} us"
                     + (" (or 2250 us repeat)" if proto == "NEC" else ""))
            return None
        body = seq[2:]                 # mark, space, mark, space, ..., stop mark
        nbits = (len(body) - 1) // 2
        if len(body) % 2 != 1 or nbits != 32:
            rep.fail(seq[0][1], f"{proto}: {nbits} data bits (+{len(body) % 2 == 0} dangling), expected 32")
            ok = False
        bits = []
        for k in range(nbits):
            m, s = body[2 * k], body[2 * k + 1]
            if not near(m[2], NEC_UNIT):
                rep.fail(m[1], f"{proto} bit {k}: burst {m[2]:.1f} us, expected {NEC_UNIT} us")
                ok = False
            if near(s[2], NEC_UNIT):
                bits.append(0)
            elif near(s[2], NEC_ONE_SPACE):
                bits.append(1)
            else:
                rep.fail(s[1], f"{proto} bit {k}: space {s[2]:.1f} us, expected {NEC_UNIT} (0) or {NEC_ONE_SPACE} (1)")
                bits.append(0)
                ok = False
        stop = body[-1]
        if len(body) % 2 == 1 and not near(stop[2], NEC_UNIT):
            rep.fail(stop[1], f"{proto} stop burst {stop[2]:.1f} us, expected {NEC_UNIT} us")
            ok = False
        if not ok or nbits != 32:
            return None
        b = [sum(bits[8 * k + i] << i for i in range(8)) for k in range(4)]
        if b[2] ^ b[3] != 0xFF:
            rep.fail(seq[0][1], f"{proto}: command 0x{b[2]:02X} and its inverse 0x{b[3]:02X} do not match")
        if proto == "SAMSUNG32" and b[0] != b[1]:
            rep.notes.append(f"cycle {seq[0][1]}: Samsung32 custom bytes differ (0x{b[0]:02X}, 0x{b[1]:02X})")
        return nec(*b, proto=proto)

    def sirc(self, seq, rep: Report) -> Optional[Frame]:
        ok = True
        bits = []
        for k in range((len(seq) - 1) // 2):
            s, m = seq[1 + 2 * k], seq[2 + 2 * k]
            if not near(s[2], SIRC_UNIT):
                rep.fail(s[1], f"SIRC bit {k}: space {s[2]:.1f} us, expected {SIRC_UNIT} us")
                ok = False
            if near(m[2], SIRC_UNIT):
                bits.append(0)
            elif near(m[2], 2 * SIRC_UNIT):
                bits.append(1)
            else:
                rep.fail(m[1], f"SIRC bit {k}: burst {m[2]:.1f} us, expected 600 (0) or 1200 (1)")
                bits.append(0)
                ok = False
        n = len(bits)
        if n not in (12, 15, 20):
            rep.fail(seq[0][1], f"SIRC frame with {n} bits, expected 12, 15 or 20")
            return None
        if not ok:
            return None
        v = sum(b << i for i, b in enumerate(bits))
        if n == 12:
            return sirc(12, v & 0x7F, v >> 7)
        if n == 15:
            return sirc(15, v & 0x7F, v >> 7)
        return sirc(20, v & 0x7F, (v >> 7) & 0x1F, v >> 12)

    def rc5(self, seq, rep: Report) -> Optional[Frame]:
        halves = [0]                    # S1 = 1: its first half is a space, merged into the idle gap
        ok = True
        for lv, a, d in seq:
            n = int(round(d / RC5_HALF))
            if n not in (1, 2) or not near(d, n * RC5_HALF):
                rep.fail(a, f"RC-5 {'mark' if lv else 'space'} of {d:.1f} us, expected 889 or 1778 us")
                ok = False
                n = max(1, min(2, n))
            halves += [lv] * n
        if len(halves) == 27:
            halves.append(0)            # last bit 0: its second half is the trailing space
        if len(halves) != 28:
            rep.fail(seq[0][1], f"RC-5 frame of {len(halves)} half-bits, expected 28 (14 bits)")
            return None
        bits = []
        for k in range(14):
            h = (halves[2 * k], halves[2 * k + 1])
            if h == (0, 1):
                bits.append(1)
            elif h == (1, 0):
                bits.append(0)
            else:
                rep.fail(seq[0][1], f"RC-5 bit {k}: no mid-bit transition")
                ok = False
                bits.append(0)
        if not ok:
            return None
        if bits[0] != 1:
            rep.fail(seq[0][1], "RC-5 start bit S1 is not 1")
            return None
        addr = sum(bits[3 + i] << (4 - i) for i in range(5))
        cmd = sum(bits[8 + i] << (5 - i) for i in range(6)) | ((1 - bits[1]) << 6)
        return rc5(bits[2], addr, cmd)

    # -- carrier -------------------------------------------------------------------------------
    def check_carrier(self, rep: Report, marks, pulses) -> None:
        fam_of_mark: Dict[Tuple[int, int], Optional[str]] = {}
        for d in rep.frames:
            fam = family(d.frame.proto) if d.frame else None
            for m in d.marks:
                fam_of_mark[m] = fam
        pi = 0
        for m in marks:
            a, b = m
            while pi < len(pulses) and pulses[pi][1] <= a:
                rep.fail(pulses[pi][0], f"carrier on during a space ({pulses[pi][1] - pulses[pi][0]} cycles high)")
                pi += 1
            inside = []
            while pi < len(pulses) and pulses[pi][0] < b:
                p = pulses[pi]
                if p[0] < a or p[1] > b:
                    rep.fail(p[0], f"carrier pulse [{p[0]}, {p[1]}) extends outside the mark [{a}, {b})")
                inside.append(p)
                pi += 1
            if not inside:
                rep.fail(a, "mark without any carrier")
                continue
            fam = fam_of_mark.get(m)
            if fam is None:
                continue
            f0 = CARRIER_HZ[fam]
            tc = self.clk / f0
            if not 0 <= inside[0][0] - a < tc:
                rep.fail(a, f"carrier starts {inside[0][0] - a} cycles after the mark (>= 1 period)")
            if not 0 <= b - inside[-1][1] < tc:
                rep.fail(inside[-1][1], f"carrier ends {b - inside[-1][1]} cycles before the mark ends (>= 1 period)")
            rises = [p[0] for p in inside]
            for k in range(len(inside)):
                hi = inside[k][1] - inside[k][0]
                if k + 1 < len(inside):
                    per = rises[k + 1] - rises[k]
                    f = self.clk / per
                    if abs(f - f0) > TOL_CARRIER_ONE * f0:
                        rep.fail(rises[k], f"{fam} carrier period {per} cycles = {f / 1000:.2f} kHz, nominal {f0 / 1000:.0f} kHz +-{TOL_CARRIER_ONE:.0%}")
                    if not DUTY_MIN <= hi / per <= DUTY_MAX:
                        rep.fail(rises[k], f"{fam} carrier duty {hi / per:.1%} outside {DUTY_MIN:.0%}..{DUTY_MAX:.0%}")
                elif hi > DUTY_MAX * tc:     # last pulse may be cut short by the mark end, not longer
                    rep.fail(rises[k], f"{fam} last carrier pulse high {hi} cycles > {DUTY_MAX:.0%} of a period")
            if len(rises) >= 3:
                fm = self.clk * (len(rises) - 1) / (rises[-1] - rises[0])
                if abs(fm - f0) > TOL_CARRIER_MEAN * f0:
                    rep.fail(a, f"{fam} burst mean carrier {fm / 1000:.3f} kHz, nominal {f0 / 1000:.0f} kHz +-{TOL_CARRIER_MEAN:.0%}")
        while pi < len(pulses):
            rep.fail(pulses[pi][0], "carrier on during a space")
            pi += 1

    # -- repeat periods --------------------------------------------------------------------------
    def check_periods(self, rep: Report) -> None:
        fr = rep.frames
        for x, y in zip(fr, fr[1:]):
            if x.frame is None or y.frame is None:
                continue
            fx, fy = x.frame, y.frame
            nec_rep = fy.proto == "NEC_REPEAT" and fx.proto in ("NEC", "NEC_REPEAT")
            if fy.proto == "NEC_REPEAT" and not nec_rep:
                rep.fail(y.start, f"NEC repeat code after {fx.proto} (nothing to repeat)")
                continue
            if not (nec_rep or fx == fy):
                continue                                  # a new key press: no period rule
            p = period_us(fy.proto)
            got = self.u(y.start - x.start)
            if not near(got, p, TOL_PERIOD):
                rep.fail(y.start, f"{fy.proto} repeated after {got / 1000:.3f} ms start to start, "
                                  f"expected {p / 1000:.3f} ms +-{TOL_PERIOD:.0%}")
