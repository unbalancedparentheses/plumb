"""Dry run of the cocotb test's host scheduling (send_plan) and decode/compare path, with no chip:
a fake harness plays a transmitter that follows INTERFACE.md's behaviour (header read when idle,
first mark 1-2 units later, 72 space units after each frame) using the reference transmitter.

Run: python3 docs/blind-trial/checkers/ir_irmp/dryrun_plan.py   (needs cocotb importable)
"""
from __future__ import annotations

import asyncio
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import ir_model as M  # noqa: E402
import test_blind_ir_irmp_checker as T  # noqa: E402

PROTO = {0: "NEC", 1: "SAMSUNG32", 2: "SIRC", 3: "RC5"}


class FakeHarness(T.IrHarness):
    def __init__(self):
        self.cycle = 0
        self.fifo = []
        self.busy_until = 0
        self.ir = [(0, 1, 0)]
        self.pending = []           # change lists not yet revealed
        self.frames = []
        self.partial = None

    def _try_start(self):
        if self.partial is not None:
            hdr, start = self.partial
            nbytes = ((hdr & 63) + 7) // 8
            if len(self.fifo) >= nbytes:        # late payload bytes arrived (NEC / Samsung byte 4)
                self.partial = None
                self._emit(hdr, self.fifo[:nbytes], start)
                del self.fifo[:nbytes]
            return
        if not self.fifo or self.cycle < self.busy_until:
            return
        hdr = self.fifo[0]
        nbytes = ((hdr & 63) + 7) // 8
        if len(self.fifo) < 1 + min(nbytes, 3):
            return
        del self.fifo[0]
        unit = M.cyc(M.unit_us(PROTO[hdr >> 6]))
        start = self.cycle + unit + unit // 2           # 1-2 units after the header is read
        self.partial = (hdr, start)
        self.pending = [(start, 0, 1)]                  # the leader mark is visible before byte 4 is needed
        self.busy_until = 1 << 62
        self._try_start()

    def _emit(self, hdr, bs, start):
        proto, nbits = hdr >> 6, hdr & 63
        t = sum(b << (8 * k) for k, b in enumerate(bs))
        bits = [(t >> i) & 1 for i in range(nbits)]
        fam = PROTO[proto]
        if fam in ("NEC", "SAMSUNG32"):
            vals = [sum(bits[8 * k + i] << i for i in range(8)) for k in range(4)] if nbits else []
            f = (M.nec_repeat() if not nbits else M.nec(*vals) if fam == "NEC" else M.samsung32(*vals))
        elif fam == "SIRC":
            v = t
            f = (M.sirc(12, v & 0x7F, v >> 7) if nbits == 12 else M.sirc(15, v & 0x7F, v >> 7) if nbits == 15
                 else M.sirc(20, v & 0x7F, (v >> 7) & 0x1F, v >> 12))
        else:
            c = 0
            for b in bits:
                c = c << 1 | b
            f = M.rc5((c >> 11) & 1, (c >> 6) & 31, (c & 63) | ((1 - ((c >> 12) & 1)) << 6))
        unit = M.cyc(M.unit_us(f.proto))
        ch, end = M.reference_transmit([(M.us(start), f)], 0)
        self.pending = [x for x in ch if x[0] >= start]
        self.busy_until = ch[-1][0] + 72 * unit
        self.frames.append(f)

    def _advance(self, n):
        for _ in range(n // 1000 + 1):
            self._try_start()
            step = min(1000, n)
            self.cycle += step
            n -= step
            if n <= 0:
                break
        self._try_start()
        while self.pending and self.pending[0][0] < self.cycle:
            c = self.pending.pop(0)
            if self.ir[-1][1:] != c[1:]:
                self.ir.append(c)

    async def push(self, b):
        if len(self.fifo) < 4:
            self.fifo.append(b)
        self._advance(65)

    async def idle(self, n):
        if n > 0:
            self._advance(n)


async def main():
    import random
    for label, plan in [
        ("nec", [(M.nec(1, 0xFE, 0x16, 0xE9), False), (M.nec_repeat(), True), (M.nec_repeat(), True),
                 (M.nec(0x34, 0x12, 0x80, 0x7F), False)]),
        ("samsung32", [(M.samsung32(7, 7, 2, 0xFD), False), (M.samsung32(7, 7, 2, 0xFD), True)]),
        ("sirc", [(M.sirc(12, 0x15, 1), False), (M.sirc(12, 0x15, 1), True), (M.sirc(15, 3, 0x97), False),
                  (M.sirc(20, 0x7F, 0x1A, 0xA5), False)]),
        ("rc5", [(M.rc5(0, 5, 0x35), False), (M.rc5(0, 5, 0x35), True), (M.rc5(1, 31, 100), False)]),
    ]:
        h = FakeHarness()
        sent = await T.send_plan(h, plan)
        rep = M.Receiver().decode(h.ir, h.cycle)
        assert rep.decoded() == sent, (label, [str(x) for x in rep.decoded()])
        per = [v for v in rep.violations if "start to start" in v[1]]
        other = [v for v in rep.violations if "start to start" not in v[1]]
        assert not other, rep.summary()
        print(f"dry run {label}: {len(sent)} frames decoded; period findings with this fake transmitter: "
              f"{[m for _, m in per]}")


if __name__ == "__main__":
    asyncio.run(main())
