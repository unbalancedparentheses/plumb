"""Pure-Python reference BMC transmitter for USB PD, written from the spec (chapter 5).

It produces a per-cycle waveform `[(level, oe), ...]` at 20 ns per cycle. It is used for two
things: to self-test the sink model (`pd_sink.py`), with knobs that break one rule at a time,
and to make the sink's GoodCRC reply that the checker drives into the chip.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

import pd_spec as S


@dataclass
class TxOptions:
    ui: float = 166.0  # cycles per bit (may be fractional)
    lead: int = 200  # idle (undriven) cycles before the transmitter starts driving
    drive_lead: int = 30  # cycles the line is driven low before the first edge (tStartDrive)
    preamble: Optional[List[int]] = None  # override the 64 preamble bits
    ordered_set: Sequence[int] = S.SOP_SET
    crc: Optional[bytes] = None  # override the CRC bytes (e.g. corrupted)
    symbol_override: Dict[int, int] = field(default_factory=dict)  # data-symbol index -> 5b code
    eop: bool = True
    truncate_symbols: Optional[int] = None  # keep only the first n symbols after the SOP
    trailing_edge: bool = True
    hold_high: Optional[float] = None  # default 1 UI
    hold_low: int = 100  # tHoldLowBMC
    release: bool = True
    tail: int = 400  # undriven cycles after release
    drop_mid: Sequence[int] = ()  # bit indices whose mid-bit transition (of a 1) is removed
    drop_boundary: Sequence[int] = ()  # bit indices whose start transition is removed
    extra_edges: Sequence[int] = ()  # extra toggles at these offsets from the first edge (glitches)
    jitter: Optional[Sequence[float]] = None  # per-edge offset in cycles, cycled


def frame_bits(msg: bytes, o: TxOptions) -> List[int]:
    bits = list(o.preamble) if o.preamble is not None else [i & 1 for i in range(S.PREAMBLE_BITS)]
    for k in o.ordered_set:
        bits += S.sym_bits(k)
    syms = S.full_frame_symbols(msg, o.crc)
    if not o.eop:
        syms = syms[:-1]
    for idx, code in o.symbol_override.items():
        syms[idx] = code
    if o.truncate_symbols is not None:
        syms = syms[: o.truncate_symbols]
    for code in syms:
        bits += S.sym_bits(code)
    return bits


def bmc_waveform(bits: Sequence[int], o: TxOptions) -> Tuple[List[Tuple[int, int]], dict]:
    """BMC-encode `bits`. Every bit starts with a transition; a 1 has a second one mid-bit.
    The line is driven low first, so bit 0's start edge rises. After the last bit comes the
    trailing edge; if it leaves the line high, the line stays high 1 UI and then goes low; the
    line is then held low for tHoldLowBMC and released."""
    t0 = o.lead + o.drive_lead
    edges: List[float] = []
    for j, b in enumerate(bits):
        start = t0 + j * o.ui
        if j not in o.drop_boundary:
            edges.append(start)
        if b and j not in o.drop_mid:
            edges.append(start + o.ui / 2)
    t_end = t0 + len(bits) * o.ui
    if o.jitter:
        edges = [e + o.jitter[i % len(o.jitter)] for i, e in enumerate(edges)]
    iedges = [int(round(e)) for e in edges]
    level_after = len(iedges) % 2  # starts low
    info = {"t0": t0, "bits": len(bits)}
    if o.trailing_edge:
        te = int(round(t_end))
        iedges.append(te)
        level_after ^= 1
        info["trailing"] = te
        last = te
        if level_after == 1:
            hh = o.ui if o.hold_high is None else o.hold_high
            last = int(round(t_end + hh))
            iedges.append(last)
            level_after = 0
    else:
        last = int(round(t_end))
        if level_after == 1:
            # no trailing edge, but still bring the line low before release
            pass
    iedges += [t0 + x for x in o.extra_edges]
    iedges.sort()
    release = last + o.hold_low if o.release else None
    total = (release if release is not None else last + o.hold_low + 2000) + o.tail
    wave: List[Tuple[int, int]] = []
    lvl = 0
    ei = 0
    for c in range(total):
        while ei < len(iedges) and iedges[ei] <= c:
            lvl ^= 1
            ei += 1
        driven = c >= o.lead and (release is None or c < release)
        wave.append((lvl if driven else 0, 1 if driven else 0))
    info["release"] = release
    info["edges"] = iedges
    return wave, info


def transmit(msg: bytes, o: Optional[TxOptions] = None) -> Tuple[List[Tuple[int, int]], dict]:
    o = o or TxOptions()
    return bmc_waveform(frame_bits(msg, o), o)


def goodcrc_message(msg_id: int, spec_rev: int = 0b10, power_role: int = 0, data_role: int = 0) -> bytes:
    """GoodCRC from a sink (Port Power Role 0, UFP), echoing the received MessageID."""
    return S.message_bytes(S.make_header(1, 0, msg_id, power_role, data_role, spec_rev))
