"""Pure-Python reference DALI control device, used only to self-test the gear model.

Written separately from `dali_gear.py` and deliberately with a different decoding method:
the gear classifies the length of every phase between two edges; this reference decodes a
backward frame by tracking the mid-bit edges (each mid-bit edge is expected one bit after
the previous one, with at most one bit-boundary edge between them). Both follow
IEC 62386-101 as described in CHECKER_NOTES.md.

The reference transmits forward frames with a configurable half-bit length and jitter and
optional faults, listens for a backward frame, and records what it decoded.
"""
from __future__ import annotations

import random
from dataclasses import dataclass, field
from typing import Callable, List, Optional, Tuple

TE_US = 1e6 / 2400.0
RX_HALF = (333.3, 500.0)
RX_DOUBLE = (666.7, 1000.0)
LISTEN_US = 12400.0        # a control device waits this long for a backward frame to start
RX_STOP_US = 2400.0


@dataclass
class RefTx:
    data: bytes
    scale: float = 1.0                     # half-bit = scale x Te
    jitter: float = 0.0                    # per-half-bit spread, fraction of Te
    gap_us: float = 25000.0                # idle before this frame, from the end of the previous
    #                                        frame on the bus (forward or backward)
    mutate: Optional[Callable[[List[int], List[int]], Tuple[List[int], List[int]]]] = None
    seed: int = 0
    listen: bool = True                    # False: no answer expected, next frame after gap_us
    # filled in by the run:
    edges: List[Tuple[int, bool]] = field(default_factory=list)   # (cycle, chip_low)
    start: int = 0
    end: int = 0
    answer: Optional[str] = None           # "none" | "valid" | "invalid"
    answer_byte: Optional[int] = None
    bf_edges: List[Tuple[int, int]] = field(default_factory=list)  # (cycle, bus level)


def decode_backward_midedge(edges: List[Tuple[int, int]], clk_hz: float) -> Optional[int]:
    """Decode an 8-bit backward frame from bus edges [(cycle, level)], or None if invalid."""
    us = lambda c: c * 1e6 / clk_hz
    inn = lambda d, w: w[0] <= us(d) <= w[1]
    if len(edges) < 2 or edges[0][1] != 0:
        return None
    # start bit: low first half, rising mid-bit edge one half bit later
    if edges[1][1] != 1 or not inn(edges[1][0] - edges[0][0], RX_HALF):
        return None
    mid = edges[1][0]
    bits: List[int] = []
    i = 2
    while i < len(edges):
        c, lvl = edges[i]
        d = c - mid
        if inn(d, RX_HALF):                 # a bit-boundary edge, then the mid-bit edge
            if i + 1 >= len(edges):
                if lvl == 1 and len(bits) == 8:
                    break               # release at the end of a final '0' bit
                return None
            c2, lvl2 = edges[i + 1]
            if not inn(c2 - c, RX_HALF):
                return None
            bits.append(1 if lvl2 == 1 else 0)
            mid = c2
            i += 2
        elif inn(d, RX_DOUBLE):             # directly the next mid-bit edge
            bits.append(1 if lvl == 1 else 0)
            mid = c
            i += 1
        else:
            return None
    if edges[-1][1] != 1 or len(bits) != 8:
        return None
    return int("".join(map(str, bits)), 2)


class RefControlDevice:
    def __init__(self, txs: List[RefTx], clk_hz: float = 1e6, first_us: float = 3000.0):
        self.clk_hz = clk_hz
        self.txs = txs
        self.k = 0
        self.te = TE_US * clk_hz / 1e6
        self.sched: List[Tuple[int, bool]] = []
        self.si = 0
        self.low = False
        self.state = "wait"
        self.next_start = self.c(first_us)
        self.listen_until = 0
        self.bf_edges: List[Tuple[int, int]] = []
        self.prev_bus = 1
        self.last_bus_edge = 0
        self.collide_at: Optional[Tuple[int, int]] = None
        self.done_cycle: Optional[int] = None

    def c(self, t_us: float) -> int:
        return int(round(t_us * self.clk_hz / 1e6))

    def _build(self, tx: RefTx, start: int) -> None:
        rng = random.Random(tx.seed)
        bits = [1]
        for b in tx.data:
            bits += [(b >> (7 - i)) & 1 for i in range(8)]
        halves: List[int] = []
        for b in bits:
            halves += [0, 1] if b else [1, 0]
        durs = [max(1, int(round(self.te * (tx.scale + (rng.uniform(-tx.jitter, tx.jitter)
                                                         if tx.jitter else 0.0)))))
                for _ in halves]
        if tx.mutate:
            halves, durs = tx.mutate(halves, durs)
        self.sched = []
        t, lvl = start, 1
        for h, d in zip(halves, durs):
            if h != lvl:
                self.sched.append((t, h == 0))
                lvl = h
            t += d
        if lvl == 0:
            self.sched.append((t, False))
        # nominal end of the last bit
        tx.start = self.sched[0][0]
        tx.end = t
        self.si = 0

    def step(self, cycle: int, bus: int) -> bool:
        """Called with the bus level of the previous cycle; returns chip_low for this cycle."""
        if bus != self.prev_bus:
            self.prev_bus = bus
            self.last_bus_edge = cycle
            if self.state == "listen" and not self.low:
                self.bf_edges.append((cycle, bus))
        if self.state == "wait" and self.k < len(self.txs) and cycle >= self.next_start:
            self._build(self.txs[self.k], cycle)
            self.state = "tx"
        if self.state == "tx":
            while self.si < len(self.sched) and self.sched[self.si][0] <= cycle:
                _, self.low = self.sched[self.si]
                self.txs[self.k].edges.append((cycle, self.low))
                self.si += 1
            if self.si >= len(self.sched) and cycle >= self.txs[self.k].end and bus == 1:
                # (bus == 1: our own final release is visible, so it is not taken as an answer)
                tx = self.txs[self.k]
                if not tx.listen:
                    tx.answer = "not listened"
                    self.k += 1
                    self.state = "wait"
                    if self.k < len(self.txs):
                        self.next_start = tx.end + self.c(self.txs[self.k].gap_us)
                    else:
                        self.done_cycle = cycle
                    return self.low
                self.state = "listen"
                self.listen_until = self.txs[self.k].end + self.c(LISTEN_US)
                self.bf_edges = []
        elif self.state == "listen":
            if self.collide_at and self.collide_at[0] <= cycle < self.collide_at[1]:
                self.low = True
            elif self.collide_at and cycle >= self.collide_at[1]:
                self.low = False
            quiet = cycle - self.last_bus_edge >= self.c(RX_STOP_US) and bus == 1
            if (not self.bf_edges and cycle >= self.listen_until) or (self.bf_edges and quiet):
                tx = self.txs[self.k]
                tx.bf_edges = list(self.bf_edges)
                if not self.bf_edges:
                    tx.answer = "none"
                    end = tx.end
                else:
                    v = decode_backward_midedge(self.bf_edges, self.clk_hz)
                    tx.answer = "invalid" if v is None else "valid"
                    tx.answer_byte = v
                    end = self.bf_edges[-1][0]
                self.k += 1
                self.state = "wait"
                if self.k < len(self.txs):
                    self.next_start = max(cycle, end + self.c(self.txs[self.k].gap_us))
                else:
                    self.done_cycle = cycle
        return self.low


def run_bus(gear, ref: RefControlDevice, max_cycles: int) -> int:
    """Run gear and reference control device on a wired-AND bus until the script ends."""
    chip_low = False
    bus = 1
    c = 0
    tick = gear.tick
    step = ref.step
    while c < max_cycles:
        chip_low = step(c, bus)
        gear_low = tick(c, chip_low)
        bus = 0 if (chip_low or gear_low) else 1
        c += 1
        if ref.done_cycle is not None and c > ref.done_cycle + ref.c(3000):
            break
    gear.finish(c)
    return c
