"""Independent USB PD sink model for the blind trial (checker side).

`analyze()` takes the CC pin as sampled every chip cycle, `[(level, oe), ...]`, recovers the
BMC bits and checks the transmit rules of the USB PD spec (chapter 5), reporting every
violation with its cycle number. `goodcrc_reply()` builds the waveform of the sink's answer.

Written from the spec only; it does not know how the chip makes the frame.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List, Optional, Sequence, Tuple

import pd_spec as S
import ref_bmc_tx as T

# Interval classes for edge-to-edge times. The spec's half UI is 75.75..92.5 cycles and the UI
# 151.5..185; the classes are wide so that out-of-spec timing is decoded and then reported.
GLITCH_MAX = 30  # shorter than this is not a BMC interval at all
SHORT_MAX = 120  # half-UI class up to here, UI class above
LONG_MAX = 250  # longer than this: a bit boundary transition is missing
# Edges are seen on the 20 ns cycle grid, so a single interval carries up to 1 cycle of sampling
# error. Per-bit limits get that 1 cycle; the average over the frame is checked without it.
QUANT = 1


@dataclass
class Bit:
    value: int
    start: int  # cycle of the bit's start transition
    end: Optional[int]  # cycle of the next bit's start transition (None if never seen)
    mid: Optional[int] = None  # cycle of the mid-bit transition of a 1


@dataclass
class SinkResult:
    violations: List[Tuple[int, str, str]] = field(default_factory=list)  # (cycle, rule, text)
    bits: List[Bit] = field(default_factory=list)
    msg: Optional[bytes] = None  # header + data objects (CRC stripped)
    crc_ok: bool = False
    header: Optional[dict] = None
    ordered_set: Optional[str] = None
    preamble_len: Optional[int] = None
    drive_start: Optional[int] = None
    first_edge: Optional[int] = None
    trailing_edge: Optional[int] = None
    final_fall: Optional[int] = None
    release: Optional[int] = None
    edges: List[int] = field(default_factory=list)
    symbols: List[Tuple[int, int]] = field(default_factory=list)  # (cycle, 5b code) after SOP

    def add(self, cycle: Optional[int], rule: str, text: str) -> None:
        self.violations.append((-1 if cycle is None else int(cycle), rule, text))

    @property
    def ok(self) -> bool:
        return not self.violations

    def rules(self) -> List[str]:
        return sorted({r for _, r, _ in self.violations})

    def report(self) -> str:
        if not self.violations:
            return "no violations"
        return "\n".join(f"  cycle {c}: [{r}] {t}" for c, r, t in self.violations)


def _recover_bits(edges: Sequence[int], res: SinkResult) -> List[Bit]:
    """BMC recovery from edge times: a boundary edge followed by a UI-long interval is a 0;
    followed by two half-UI intervals, a 1. Anything else is a violation, reported, after which
    decoding resynchronises on the next edge."""
    bits: List[Bit] = []
    k = 0
    n = len(edges)
    while k < n:
        if k + 1 >= n:
            bits.append(Bit(0, edges[k], None))  # last edge: a bit with no end seen
            break
        iv = edges[k + 1] - edges[k]
        if iv < GLITCH_MAX:
            res.add(edges[k + 1], "bmc_glitch", f"edge only {iv} cycles after the previous one")
            k += 1
            continue
        if iv > LONG_MAX:
            res.add(edges[k], "bmc_boundary_transition",
                    f"no transition for {iv} cycles (> 1 UI): a bit-boundary transition is missing")
            bits.append(Bit(0, edges[k], edges[k + 1]))
            k += 1
            continue
        if iv > SHORT_MAX:
            bits.append(Bit(0, edges[k], edges[k + 1]))
            k += 1
            continue
        # a half-UI interval: must be followed by a second half-UI interval
        if k + 2 < n and GLITCH_MAX <= edges[k + 2] - edges[k + 1] <= SHORT_MAX:
            bits.append(Bit(1, edges[k], edges[k + 2], mid=edges[k + 1]))
            k += 2
            continue
        res.add(edges[k + 1], "bmc_transition",
                f"half-UI interval ({iv} cycles) not followed by a second half: a mid-bit or "
                f"boundary transition is missing or extra")
        k += 1
    return bits


def analyze(trace: Sequence[Tuple[int, int]], base: int = 0, expect_power_role: Optional[int] = 1,
            check_content: bool = True) -> SinkResult:
    """Check one frame. `trace[i]` is (CC level, CC driven) at cycle `base + i`."""
    res = SinkResult()
    n = len(trace)
    start = next((i for i in range(n) if trace[i][1]), None)
    if start is None:
        res.add(base, "no_frame", "CC never driven")
        return res
    rel = next((i for i in range(start, n) if not trace[i][1]), None)
    res.drive_start = base + start
    if rel is None:
        res.add(base + n - 1, "release", "CC still driven at the end of the observation")
        rel = n
    else:
        res.release = base + rel
        again = next((i for i in range(rel, n) if trace[i][1]), None)
        if again is not None:
            res.add(base + again, "release", "CC driven again after it was released")
    edges = [base + i for i in range(start + 1, rel) if trace[i][0] != trace[i - 1][0]]
    if trace[start][0] == 1:
        # Driving starts high: taken as the first (rising) edge, the undriven line counting as low.
        edges.insert(0, base + start)
    res.edges = edges
    if not edges:
        res.add(res.drive_start, "no_frame", "CC driven but never toggles")
        return res
    res.first_edge = edges[0]
    lead = edges[0] - res.drive_start
    if lead > S.T_START_DRIVE:
        res.add(res.drive_start, "tStartDrive",
                f"driven {lead} cycles ({lead * 20} ns) before the first preamble edge (> 1 us)")

    bits = _recover_bits(edges, res)
    res.bits = bits
    vals = [b.value for b in bits]

    # --- Preamble and ordered set ---
    i = 1
    while i < len(vals) and vals[i] != vals[i - 1]:
        i += 1
    cand = []
    for p in (i - 1, i):
        if 0 <= p and p + 20 <= len(vals):
            cand.append(p)
    p = None
    for c in cand:
        syms = [S.bits_sym(vals[c + 5 * j: c + 5 * j + 5]) for j in range(4)]
        if syms[0] in S.KCODES:
            p = c
            break
    if p is None:
        res.add(res.first_edge, "preamble", "no ordered set found after the preamble")
        return res
    res.preamble_len = p
    pre = vals[:p]
    if pre != [j & 1 for j in range(S.PREAMBLE_BITS)]:
        why = []
        if len(pre) != S.PREAMBLE_BITS:
            why.append(f"{len(pre)} bits, not 64")
        if pre and pre[0] != 0:
            why.append("starts with 1")
        if pre and pre[-1] != 1:
            why.append("ends with 0")
        res.add(bits[0].start, "preamble", "preamble wrong: " + (", ".join(why) or "not alternating"))
    syms = tuple(S.bits_sym(vals[p + 5 * j: p + 5 * j + 5]) for j in range(4))
    res.ordered_set = S.ORDERED_SETS.get(syms, "unknown")
    if syms != S.SOP_SET:
        for j, (got, want) in enumerate(zip(syms, S.SOP_SET)):
            if got != want:
                res.add(bits[p + 5 * j].start, "sop",
                        f"ordered set K-code {j + 1} is {S.describe_5b(got)}, SOP needs {S.KCODES[want]}"
                        f" (ordered set: {res.ordered_set})")

    # --- Data symbols up to EOP ---
    q = p + 20
    nibbles: List[Optional[int]] = []
    eop_at = None
    while q + 5 <= len(vals):
        code = S.bits_sym(vals[q:q + 5])
        cyc = bits[q].start
        res.symbols.append((cyc, code))
        if code == S.EOP:
            eop_at = q
            break
        if code in S.DECODE_5B:
            nibbles.append(S.DECODE_5B[code])
        else:
            res.add(cyc, "4b5b", f"symbol {len(res.symbols)} after SOP is {S.describe_5b(code)}")
            nibbles.append(None)
        q += 5
    if eop_at is None:
        res.add(bits[min(q, len(bits) - 1)].start, "eop", "no EOP found")
        last_bit = len(bits) - 1
    else:
        last_bit = eop_at + 4

    # --- Bit timing for every bit up to the end of EOP ---
    for j in range(min(last_bit + 1, len(bits))):
        b = bits[j]
        if b.end is None:
            continue
        ui = b.end - b.start
        if not S.UI_MIN - QUANT <= ui <= S.UI_MAX + QUANT:
            res.add(b.start, "bit_rate", f"bit {j} lasts {ui} cycles ({1e6 / (ui * 20):.1f} kbit/s), "
                    f"outside 270..330 kbit/s")
        if b.value == 1 and b.mid is not None:
            h1, h2 = b.mid - b.start, b.end - b.mid
            lo, hi = S.HALF_MIN - QUANT, S.HALF_MAX + QUANT
            if not (lo <= h1 <= hi and lo <= h2 <= hi):
                res.add(b.mid, "half_bit", f"bit {j} (1) halves {h1}/{h2} cycles, outside "
                        f"{S.HALF_MIN}..{S.HALF_MAX}")
    if eop_at is not None and last_bit < len(bits):
        span = bits[last_bit].end
        if span is not None:
            avg = (span - bits[0].start) / (last_bit + 1)
            if not S.UI_MIN <= avg <= S.UI_MAX:
                res.add(bits[0].start, "bit_rate", f"average bit time {avg:.2f} cycles outside spec")

    # --- Bytes, CRC, header ---
    if eop_at is not None and None not in nibbles:
        if len(nibbles) % 2:
            res.add(bits[eop_at].start, "layout", f"odd number of data symbols ({len(nibbles)})")
        data = bytes(nibbles[2 * k] | (nibbles[2 * k + 1] << 4) for k in range(len(nibbles) // 2))
        if len(data) < 6:
            res.add(bits[eop_at].start, "layout", f"only {len(data)} bytes between SOP and EOP")
        else:
            msg, crc = data[:-4], data[-4:]
            res.msg = msg
            res.crc_ok = S.crc_bytes(msg) == crc and S.crc32_register(data) == S.CRC_RESIDUAL
            if not res.crc_ok:
                crc_cyc = bits[p + 20 + 10 * len(msg)].start
                res.add(crc_cyc, "crc32", f"CRC-32 {crc.hex()} != expected {S.crc_bytes(msg).hex()}")
            h = S.parse_header(int.from_bytes(msg[:2], "little"))
            res.header = h
            hcyc = bits[p + 20].start
            if h["extended"] == 0 and len(msg) != 2 + 4 * h["ndo"]:
                res.add(hcyc, "layout", f"header says {h['ndo']} data objects, frame has "
                        f"{(len(msg) - 2) / 4:g}")
            if check_content:
                if h["spec_rev"] == 3:
                    res.add(hcyc, "header", "Specification Revision 11b is reserved")
                if expect_power_role is not None and h["power_role"] != expect_power_role:
                    res.add(hcyc, "header", f"Port Power Role {h['power_role']}, expected {expect_power_role}")
                if h["extended"] == 0:
                    table = S.CONTROL_TYPES if h["ndo"] == 0 else S.DATA_TYPES
                    if h["type"] not in table:
                        res.add(hcyc, "header", f"reserved message type {h['type']} "
                                f"({'control' if h['ndo'] == 0 else 'data'})")
                    if h["ndo"] and h["type"] == 1:
                        pdos = [int.from_bytes(msg[2 + 4 * k: 6 + 4 * k], "little") for k in range(h["ndo"])]
                        for e in S.check_source_caps(pdos):
                            res.add(hcyc, "source_caps", e)

    # --- Trailing edge, hold, release ---
    if eop_at is not None and last_bit < len(bits):
        te = bits[last_bit].end
        if te is None:
            res.add(bits[last_bit].start, "trailing_edge", "no trailing edge after EOP")
        else:
            res.trailing_edge = te
            after = [e for e in edges if e > te]
            lvl_after = trace[te - base][0]
            if lvl_after == 0:
                fall = te
                if after:
                    res.add(after[0], "trailing_edge", f"{len(after)} edge(s) after the trailing edge, "
                            f"which left CC low")
            else:
                if not after:
                    res.add(te, "trailing_edge", "trailing edge left CC high and it never went low")
                    fall = None
                else:
                    fall = after[0]
                    hh = fall - te
                    if not S.UI_MIN - QUANT <= hh <= S.UI_MAX + QUANT:
                        res.add(te, "trailing_edge", f"CC held high {hh} cycles after the trailing edge, "
                                f"not 1 UI")
                    if len(after) > 1:
                        res.add(after[1], "trailing_edge", f"{len(after) - 1} extra edge(s) after the "
                                f"final high-to-low edge")
            res.final_fall = fall
            if res.release is not None and fall is not None:
                hold = res.release - fall
                if hold < S.T_HOLD_LOW_MIN:
                    res.add(fall, "tHoldLowBMC", f"released {hold} cycles after the final fall (< 1 us)")
                if hold > S.T_HOLD_LOW_MAX:
                    res.add(fall, "tHoldLowBMC", f"released {hold} cycles after the final fall (> 23 us)")
                if trace[res.release - 1 - base][0] != 0:
                    res.add(res.release, "release", "CC released while high")
            if res.release is not None and res.release - te > S.T_END_DRIVE_MAX:
                res.add(te, "tEndDriveBMC", f"released {res.release - te} cycles after the end of "
                        f"the last bit (> 23 us)")
    return res


def goodcrc_reply(msg_id: int, mode: str = "good", ui: float = 166.0, spec_rev: int = 0b10,
                  lead: int = 0) -> Tuple[List[int], dict]:
    """The sink's reply as a list of CC levels per cycle (starting `lead` cycles from now).

    modes: good, bad_crc, bad_id, bad_role, invalid_5b, truncated, long (1 data object),
    not_goodcrc (an Accept), none."""
    if mode == "none":
        return [], {"bits": 0}
    mid, role, mtype, ndo, objs = msg_id, 0, 1, 0, []
    if mode == "bad_id":
        mid = (msg_id + 1) & 7
    if mode == "bad_role":
        role = 1
    if mode == "not_goodcrc":
        mtype = 3
    if mode == "long":
        ndo, objs, mtype = 1, [0x12345678], 4  # Sink_Capabilities, 1 PDO: not 2 bytes
    msg = S.message_bytes(S.make_header(mtype, ndo, mid, role, 0, spec_rev), objs)
    o = T.TxOptions(ui=ui, lead=lead, drive_lead=20, tail=0)
    if mode == "bad_crc":
        c = bytearray(S.crc_bytes(msg))
        c[1] ^= 0x10
        o.crc = bytes(c)
    if mode == "invalid_5b":
        o.symbol_override = {2: 0b00000}
    if mode == "truncated":
        o.truncate_symbols = 4
        o.trailing_edge = False
    wave, info = T.transmit(msg, o)
    info["msg"] = msg
    return [lvl for lvl, _ in wave], info
