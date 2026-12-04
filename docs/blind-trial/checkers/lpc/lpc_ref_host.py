"""A small pure-Python LPC host, written from the LPC 1.1 specification, used only to debug the
peripheral model (`lpc_peripheral.py`) without the chip. It produces the same pad signals the
chip would (uio_out / uio_oe per 20 ns cycle, pin map of INTERFACE.md) and can inject one
protocol fault at a time, so the self-test can show each check fires.

LCLK: one clock is `P` chip cycles (P random in [6, 15]); LCLK is high on the last of them
only. Host outputs change in the first cycle after a rising edge (hold 20 ns, setup P-1 cycles).
"""
from __future__ import annotations

import random
from dataclasses import dataclass
from typing import Generator, List, Optional

from lpc_peripheral import LCLK, LFRAME, LRESET, Req, STATUS_ABORT, STATUS_ERROR, STATUS_READY

FAULTS = (
    "cyctype_bit0", "cyctype_dma", "start_reserved", "addr_lsn_first", "wdata_msn_first",
    "rdata_msn_first", "tar1_not_ones", "tar2_driven", "host_drives_in_sync", "frame_mid",
    "short_abort", "abort_no_stop", "abort_then_start", "early_abort", "abort_on_wait",
    "no_abort", "setup0", "clk_high2", "lreset", "start_two_clocks",
)


@dataclass
class Clk:
    lad: Optional[int]        # None: host releases LAD
    frame: int = 1            # LFRAME# level
    setup0: bool = False      # fault: change LAD in the rise cycle itself
    clk_high2: bool = False   # fault: LCLK high for 2 cycles
    lreset: int = 1


class RefHost:
    def __init__(self, seed: int = 0, fault: Optional[str] = None, idle_clocks: bool = True):
        assert fault is None or fault in FAULTS, fault
        self.rng = random.Random(seed)
        self.fault = fault
        self.idle_clocks = idle_clocks
        self.queue: List[Req] = []
        self.results: List[tuple] = []     # (status, data)
        self.uin = 0
        self._gen = self._cycles()
        self._prev_lad: Optional[int] = 0xF
        self._in_txn = False
        self._sample = 0xF

    def step(self, uin: int):
        self.uin = uin
        return next(self._gen)

    def busy(self) -> bool:
        return bool(self.queue) or self._in_txn

    # -------------------------------------------------------------- pads per cycle
    def _cycles(self) -> Generator:
        self._in_txn = False
        while True:
            if not self.queue:
                yield self._pads(0xF, 1, 0, 1)
                continue
            req = self.queue.pop(0)
            self._in_txn = True
            for _ in range(self.rng.randint(0, 2) if self.idle_clocks else 0):
                yield from self._emit(Clk(0xF))
            g = self._txn(req)
            try:
                c = next(g)
                while True:
                    yield from self._emit(c)
                    c = g.send(self._sample)
            except StopIteration as e:
                self.results.append(e.value)
            self._in_txn = False

    def _pads(self, lad: Optional[int], frame: int, lclk: int, lreset: int):
        out = (0 if lad is None else lad) | (LCLK if lclk else 0) | (LFRAME if frame else 0) \
            | (LRESET if lreset else 0)
        oe = (0 if lad is None else 0xF) | LCLK | LFRAME | LRESET
        return out, oe

    def _emit(self, c: Clk):
        p = self.rng.randint(6, 15)
        for k in range(p):
            hi = k == p - 1 or (c.clk_high2 and k == p - 2)
            lad = c.lad
            if c.setup0 and k < p - 1:
                lad = self._prev_lad
            if hi and k == p - 1:
                self._sample = self.uin & 0xF       # level on the pads at the rising edge
            yield self._pads(lad, c.frame, hi, c.lreset)
        self._prev_lad = c.lad

    # -------------------------------------------------------------- one cycle
    def _txn(self, r: Req):
        f = self.fault
        if f == "start_two_clocks":
            yield Clk(0b0101, frame=0)
        yield Clk(0b0001 if f == "start_reserved" else 0b0000, frame=0)
        ct = (0b0000 if r.kind == "io" else 0b0100) | (0b0010 if r.write else 0)
        if f == "cyctype_bit0":
            ct |= 1
        if f == "cyctype_dma":
            ct = 0b1000 | (ct & 2)
        yield Clk(ct)
        n = 4 if r.kind == "io" else 8
        nibs = [(r.addr >> (4 * k)) & 0xF for k in range(n - 1, -1, -1)]
        if f == "addr_lsn_first":
            nibs.reverse()
        for i, x in enumerate(nibs):
            yield Clk(x, frame=0 if (f == "frame_mid" and i == 1) else 1,
                      setup0=(f == "setup0" and i == 2), clk_high2=(f == "clk_high2" and i == 1),
                      lreset=0 if (f == "lreset" and i == 1) else 1)
        if r.write:
            d = [r.data & 0xF, r.data >> 4]
            if f == "wdata_msn_first":
                d.reverse()
            for x in d:
                yield Clk(x)
        yield Clk(0x0 if f == "tar1_not_ones" else 0xF)
        yield Clk(0xF if f == "tar2_driven" else None)
        undef = waits = 0
        while True:
            s = yield Clk(0xF if f == "host_drives_in_sync" else None)
            if s in (0b0000, 0b1010):
                break
            if s in (0b0101, 0b0110):
                waits += 1
                if f == "abort_on_wait" and waits == 2:
                    return (yield from self._abort(s))
                continue
            undef += 1
            limit = {"early_abort": 1, "no_abort": 6}.get(f, 3)
            if undef == limit:
                return (yield from self._abort(s))
        status = STATUS_READY if s == 0 else STATUS_ERROR
        data = None
        if not r.write:
            lo = yield Clk(None)
            hi = yield Clk(None)
            data = (lo << 4 | hi) if f == "rdata_msn_first" else (hi << 4 | lo)
        yield Clk(None)          # target TAR, clock 1 (target drives 1111)
        yield Clk(None)          # target TAR, clock 2 (floating)
        return status, data

    def _abort(self, nibble: int):
        f = self.fault
        n = 2 if f == "short_abort" else 4
        for i in range(n):
            last = i == n - 1
            lad = None
            if last:
                lad = {"abort_no_stop": 0b0000, "abort_then_start": 0b0000}.get(f, 0xF)
            yield Clk(lad, frame=0)
        if f == "abort_no_stop":
            yield Clk(0xF, frame=0)   # 1111 only on the 5th clock
        yield Clk(0xF)
        return STATUS_ABORT, nibble
