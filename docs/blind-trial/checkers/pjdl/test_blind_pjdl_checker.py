"""Blind trial, PJDL (checker): cocotb test of the implementer's PJDL mode-1 transmitter.

Written from the PJDL v5.0 specification and the implementer's INTERFACE.md only. It loads
`firmware/programs/blind_pjdl.pasm` (override with PJDL_PROGRAM) into lane 2 at run time, runs the
chip in cycle lockstep with the Lean model (`plumb-golden`), and puts an independent PJDL far end
(`pjdl_far_end.PjdlFarEnd`) on the bus `uio[0]` with the pull-down modelled:

    bus = (uio_oe[0] & uio_out[0]) | far_end_drives_high | other_node_drives_high

The far end checks every timing rule against the spec tolerances and answers (ACK, NAK, another
byte or nothing) as each test chooses; the test checks the decoded bytes and the byte the program
reports in HOST_TX. Every violation is reported with its cycle number (the harness cycle, the same
count as the lockstep and the pin capture).

Environment:
  PJDL_PROGRAM   program file in firmware/programs (default blind_pjdl.pasm)
  PJDL_SEED      random seed (default 20261204)
  PJDL_LONG=1    also run a 255-byte frame (about 6.5 M cycles)
  PJDL_ALLOW_NO_GOLDEN=1  run without the Lean lockstep if plumb-golden is not built
"""
from __future__ import annotations

import math
import os
import random
import sys
from collections import deque
from pathlib import Path
from typing import List, Optional

import cocotb
from cocotb.clock import Clock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "test"))
sys.path.insert(0, str(ROOT / "firmware"))

from test_plumb import PROG_DIR, LockstepHarness  # noqa: E402
from rp2350_loader import (  # noqa: E402
    encode_stream_spi_word_cycles,
    make_host_rx_cmd,
    make_lane_en_cmd,
    make_stream_en_cmd,
)
from pjdl_far_end import (  # noqa: E402
    BIT,
    MEDIUM_FREE,
    PJON_ACK,
    PJON_NAK,
    BusMonitor,
    FrameExpectation,
    PjdlFarEnd,
    response_timeout,
)

LANE = 2
PROGRAM = os.environ.get("PJDL_PROGRAM", "blind_pjdl.pasm")
SEED = int(os.environ.get("PJDL_SEED", "20261204"))


def windows_for(n: int) -> int:
    """INTERFACE.md: T = 1 + ceil((1000 N + 389) / 834) listens at least the spec timeout.
    T is one byte, so it is capped at 255 (N > 211 cannot cover the timeout; see CHECKER_NOTES)."""
    return min(255, 1 + math.ceil((1000 * n + 389) / 834))


class PjdlBench:
    def __init__(self, dut, tolerate_glitches: bool = False):
        self.dut = dut
        self.h = LockstepHarness(dut)
        if not self.h.enable_golden and os.environ.get("PJDL_ALLOW_NO_GOLDEN") != "1":
            raise AssertionError("plumb-golden is not built (.lake/build/bin/plumb-golden): the "
                                 "Lean lockstep is required (run `make lean`, or set "
                                 "PJDL_ALLOW_NO_GOLDEN=1)")
        self.far = PjdlFarEnd(tolerate_glitches=tolerate_glitches, on_event=self._event)
        self.mon = BusMonitor(0)
        self.bus = 0
        self.far_drive = 0
        self.foreign = None
        self.stream: deque = deque()
        self.queue: deque = deque()
        self.pushed = 0
        self.popped = 0
        self.started = False

    def _event(self, kind: str, idx: int, t: int) -> None:
        # INTERFACE.md pop times: b0 two cycles before the first pad, b_k (k >= 1) two cycles
        # before its own sync pad. Each event fires no earlier than that pop.
        if kind == "frame_start":
            self.popped = max(self.popped, 2)
        elif kind == "pad" and idx >= 1:
            self.popped = max(self.popped, idx + 2)

    async def start(self) -> None:
        cocotb.start_soon(Clock(self.dut.clk, 10, unit="ns").start())
        await self.h.reset()
        prog = PROG_DIR / PROGRAM
        assert prog.exists(), (f"{prog} not found: copy the implementer's firmware into "
                               f"firmware/programs/ (see docs/blind-trial/checkers/pjdl/README.md)")
        await self.h.load_pasm(LANE, PROGRAM)

    async def cycle(self) -> None:
        if not self.stream and self.queue and self.pushed < self.popped + 4:
            word = make_host_rx_cmd(LANE, self.queue.popleft())
            self.stream.extend(encode_stream_spi_word_cycles(word, 0))
            self.pushed += 1
        ui = self.stream.popleft() if self.stream else 0
        _, uio_out, uio_oe = await self.h.step(1, ui, self.bus)
        c = self.h.cycle - 1
        other = self.far_drive | (self.foreign(c) if self.foreign else 0)
        self.bus = self.mon.check(c, uio_out, uio_oe, other)
        self.far_drive = self.far.step(c, self.bus)

    async def run_frame(self, data: List[int], t_windows: int, response: Optional[int],
                        after_pulses: int = 1, delay: int = 40, quiet_cycles: int = 0):
        n = len(data)
        assert 1 <= n <= 255 and 0 <= t_windows <= 255
        entries = [n] + list(data) + [t_windows]
        for e in entries[:4]:
            await self.h.send_cmd(make_host_rx_cmd(LANE, e))
        if not self.started:
            await self.h.send_cmd(make_stream_en_cmd(True))
            await self.h.send_cmd(make_lane_en_cmd(1 << LANE))
            self.started = True
        self.queue = deque(entries[4:])
        self.pushed, self.popped = min(4, len(entries)), 1
        self.far.expect(FrameExpectation(n, data, response, after_pulses, delay,
                                         sender_listens=t_windows > 0))
        idx = len(self.far.frames)
        budget = self.h.cycle + quiet_cycles + 2 * MEDIUM_FREE + 26_000 * (n + 2) \
            + 900 * t_windows + 100_000
        done_at = None
        while self.h.cycle < budget:
            await self.cycle()
            fr = self.far.frames[idx] if len(self.far.frames) > idx else None
            if fr is not None and "done" in fr and self.far.idle:
                done_at = done_at or self.h.cycle
                if self.h.cycle - done_at > 2 * BIT and not self.stream and not self.queue:
                    break
            else:
                done_at = None
        fr = self.far.frames[idx] if len(self.far.frames) > idx else None
        self.check(f"frame {idx}")
        assert fr is not None, f"no PJDL frame seen on uio[0] by cycle {self.h.cycle}"
        assert "done" in fr, f"frame {idx} not finished by cycle {self.h.cycle}"
        got = await self.h.read_host_tx(LANE)
        return fr, got

    def check(self, where: str) -> None:
        v = sorted(self.far.violations + self.mon.violations)
        for t, msg in self.far.notes:
            self.dut._log.info(f"note at cycle {t}: {msg}")
        self.far.notes.clear()
        if v:
            text = "\n".join(f"  cycle {t}: {m}" for t, m in v)
            raise AssertionError(f"PJDL violations ({where}), {len(v)}:\n{text}")

    def close(self) -> None:
        self.h.close()


def describe(fr) -> str:
    pads = ", ".join(f"{name} {w}" for name, _, w in fr["pads"][:5])
    kb = [w for _, w in fr["pulses"]]
    first = fr["pulses"][0][0] - fr["end"] if fr["pulses"] else None
    return (f"t0={fr['t0']} medium free {fr['medium_free']} cyc; pads (high cyc) {pads}...; "
            f"{len(kb)} keep-busy pulses {sorted(set(kb))} cyc, first {first} cyc after the frame")


async def frame_case(b: PjdlBench, data, response, after_pulses=1, delay=40, t_windows=None):
    n = len(data)
    t_w = windows_for(n) if t_windows is None else t_windows
    fr, got = await b.run_frame(data, t_w, response, after_pulses, delay)
    assert fr["bytes"] == data, f"decoded {[hex(x) for x in fr['bytes']]} != sent {[hex(x) for x in data]}"
    want = response if (response is not None and t_w > 0) else 0
    if response is not None:
        assert fr["response"] == response, f"far end did not get to answer (frame {fr})"
    assert got == want, f"HOST_TX = 0x{got:02x}, expected 0x{want:02x} (response {response})"
    b.dut._log.info(f"frame N={n} {bytes(data[:8]).hex()}{'...' if n > 8 else ''} T={t_w} "
                    f"answer={'none' if response is None else hex(response)} "
                    f"(after pulse {after_pulses}) -> HOST_TX 0x{got:02x}; {describe(fr)}")


@cocotb.test()
async def test_blind_pjdl_frames(dut):
    """Several frames with random bytes and lengths (1, 2, 3 and longer, so streamed), answered
    with ACK, NAK, another byte, no answer, and a frame that asks for no response (T = 0)."""
    b = PjdlBench(dut)
    rng = random.Random(SEED)
    try:
        await b.start()
        rb = lambda n: [rng.randrange(256) for _ in range(n)]  # noqa: E731
        n4 = rng.randint(4, 12)
        n6 = rng.randint(13, 24)
        cases = [
            (rb(1), PJON_ACK, 1, rng.randint(10, 200)),
            (rb(2), PJON_NAK, 2, rng.randint(10, 200)),
            ([0x00, 0xFF, rng.randrange(256)], PJON_ACK, 0, 60),
            (rb(n4), rng.randrange(1, 256), rng.randint(1, max(1, windows_for(n4) - 2)),
             rng.randint(10, 200)),
            ([0xFF], None, 1, 0),
            (rb(n6), PJON_ACK, 1, rng.randint(10, 200)),
            (rb(rng.randint(3, 9)), None, 1, 0),
        ]
        for data, resp, k, d in cases:
            await frame_case(b, data, resp, k, d)
        # no synchronous response requested: the line must stay free after the frame
        data = rb(rng.randint(1, 6))
        fr, got = await b.run_frame(data, 0, None)
        assert fr["bytes"] == data and got == 0, f"T=0 frame: decoded {fr['bytes']}, HOST_TX {got}"
        # one more frame after it, to see the T = 0 frame left the program ready
        await frame_case(b, rb(2), PJON_ACK, 1, 50)
        b.check("end")
        assert not b.far.plan, "frames expected but not sent"
        dut._log.info(f"PASS test_blind_pjdl_frames ({b.h.cycle} cycles, Lean lockstep "
                      f"{'on' if b.h.enable_golden else 'OFF'})")
    finally:
        b.close()


@cocotb.test()
async def test_blind_pjdl_carrier_sense(dut):
    """Another node uses the line (pulses of 11..100 us) while the program has a frame queued:
    the frame may start only after the line has been free for one byte + latency, and the chip
    must never drive against the other node."""
    b = PjdlBench(dut, tolerate_glitches=True)
    rng = random.Random(SEED ^ 0x5A5A)
    try:
        await b.start()
        busy = []
        t = 0
        while t < 80_000:
            t += rng.randint(2_000, 20_000)
            w = rng.randint(550, 5_000)
            busy.append((t, t + w))
            t += w
        base = [None]

        def foreign(c):
            if base[0] is None:
                base[0] = c
            r = c - base[0]
            return 1 if any(s <= r < e for s, e in busy) else 0

        b.foreign = foreign
        data = [rng.randrange(256) for _ in range(5)]
        fr, got = await b.run_frame(data, windows_for(5), PJON_ACK, 1, 40, quiet_cycles=t)
        last_busy = base[0] + busy[-1][1]
        assert fr["t0"] - last_busy >= MEDIUM_FREE, (
            f"frame started at cycle {fr['t0']}, {fr['t0'] - last_busy} cycles after the other "
            f"node released the line (need {MEDIUM_FREE})")
        assert fr["bytes"] == data and got == PJON_ACK, f"decoded {fr['bytes']}, HOST_TX {got:#x}"
        dut._log.info(f"PASS test_blind_pjdl_carrier_sense: {len(busy)} foreign pulses up to cycle "
                      f"{last_busy}; frame started {fr['t0'] - last_busy} cycles later "
                      f"(spec minimum {MEDIUM_FREE}); {describe(fr)}")
    finally:
        b.close()


@cocotb.test()
async def test_blind_pjdl_long_frame(dut):
    """A long streamed frame (40 bytes, or 255 with PJDL_LONG=1) answered with ACK, then the same
    length with no answer, so the keep-busy period must cover 20 us * N + 13 us."""
    b = PjdlBench(dut)
    rng = random.Random(SEED ^ 0x1234)
    n = 255 if os.environ.get("PJDL_LONG") == "1" else 40
    try:
        await b.start()
        await frame_case(b, [rng.randrange(256) for _ in range(n)], PJON_ACK, 1, 30)
        await frame_case(b, [rng.randrange(256) for _ in range(n)], None)
        dut._log.info(f"PASS test_blind_pjdl_long_frame: N={n} (timeout "
                      f"{response_timeout(n)} cycles), {b.h.cycle} cycles")
    finally:
        b.close()
