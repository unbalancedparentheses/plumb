"""Pure-Python PJDL mode-1 reference transmitter, written from the PJDL v5.0 specification, used
only to self-test the far-end model (`pjdl_far_end.py`) without a simulator.

`step(t, bus)` is called once per cycle with the bus level and returns (oe, out) for the next
cycle, like a push-pull pin. Every timing is a parameter so that the self-test can also build
transmitters that break one rule at a time.
"""
from __future__ import annotations

from typing import Dict, List, Optional

from pjdl_far_end import BIT, KEEP_BUSY, MEDIUM_FREE, PAD, response_timeout


class RefTx:
    def __init__(self, frames: List[List[int]], **kw):
        self.frames = [list(f) for f in frames]
        self.pad_hi = kw.get("pad_hi", PAD)
        self.pad_lo = kw.get("pad_lo", BIT)
        self.bit = kw.get("bit", BIT)
        self.first_pad_hi = kw.get("first_pad_hi", None)  # preamble
        self.init_pads = kw.get("init_pads", 3)
        self.msb_first = kw.get("msb_first", False)
        self.carrier = kw.get("carrier", MEDIUM_FREE + 100)
        self.kb = kw.get("kb", KEEP_BUSY)
        self.kb_gap = kw.get("kb_gap", 270)
        self.listen = kw.get("listen", True)        # keep busy and listen after each frame
        self.listen_extra = kw.get("listen_extra", 834)
        self.stretch: Dict = kw.get("stretch", {})  # (frame, byte, bit) -> extra cycles
        self.pad_jitter = kw.get("pad_jitter", None)  # callable -> extra cycles per pad
        self.drive_in_response = kw.get("drive_in_response", False)
        self.bus = 0
        self.t = 0
        self.oe, self.out = 0, 0
        self.responses: List[Optional[int]] = []
        self.done = False
        self._gen = self._run()
        next(self._gen)

    def step(self, t: int, bus: int):
        self.t, self.bus = t, bus & 1
        self._gen.send(bus)
        return self.oe, self.out

    def _hold(self, oe: int, out: int, n: int):
        self.oe, self.out = oe, out
        for _ in range(n):
            yield

    def _run(self):
        yield
        for fi, data in enumerate(self.frames):
            # carrier sense: the line must read low for `carrier` consecutive cycles
            low = 0
            while low < self.carrier:
                low = low + 1 if self.bus == 0 else 0
                yield
            yield from self._hold(1, 0, 4)
            pads = [self.first_pad_hi or self.pad_hi] + [self.pad_hi] * (self.init_pads - 1)
            for p in pads:
                j = self.pad_jitter() if self.pad_jitter else 0
                yield from self._hold(1, 1, p + j)
                yield from self._hold(1, 0, self.pad_lo)
            for bi, b in enumerate(data):
                j = self.pad_jitter() if self.pad_jitter else 0
                yield from self._hold(1, 1, self.pad_hi + j)
                yield from self._hold(1, 0, self.pad_lo)
                for i in range(8):
                    v = (b >> (7 - i)) & 1 if self.msb_first else (b >> i) & 1
                    yield from self._hold(1, v, self.bit + self.stretch.get((fi, bi, i), 0))
            self.oe, self.out = 0, 0
            yield
            self.responses.append((yield from self._listen(len(data))) if self.listen else None)
        self.oe, self.out = 0, 0
        self.done = True
        while True:
            yield

    def _listen(self, n: int):
        start = self.t
        limit = start + response_timeout(n) + self.listen_extra
        while self.t < limit:
            yield from self._hold(0, 0, self.kb_gap)
            if self.bus:
                t_r = self.t
                while self.bus:
                    yield
                if self.t - t_r >= PAD // 2:
                    # first pad seen: second pad, then 8 bits sampled at their centres
                    while not self.bus:
                        yield
                    while self.bus:
                        yield
                    f = self.t
                    v = 0
                    for i in range(8):
                        while self.t < f + self.bit * (i + 1) + self.bit // 2:
                            if self.drive_in_response and i == 3:
                                self.oe, self.out = 1, 1
                            yield
                        v |= self.bus << i
                    self.oe, self.out = 0, 0
                    return v
            yield from self._hold(1, 1, self.kb)
            self.oe, self.out = 0, 0
        return None
