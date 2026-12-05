"""Shared helpers for the protocol census tests (`test/census_*.py`, `make census`).

Every census test runs one shipped program on the RTL in cycle-by-cycle lockstep with the Lean
golden model (`LockstepHarness` from `test_plumb.py`), wires it to an independent far-end model
written from the protocol's specification, and records the pins for sigrok
(`PLUMB_CAPTURE_DIR`). One sample is one 20 ns cycle of the 50 MHz design clock.
"""
from __future__ import annotations

from typing import Callable, Dict, Iterable, List, Optional, Sequence, Tuple

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge, Timer

from test_plumb import PROG_DIR, LockstepHarness  # first: puts firmware/ on sys.path

import plumb_asm  # noqa: E402
from rp2350_loader import (
    encode_stream_spi_word_cycles,
    make_host_rx_cmd,
    make_lane_en_cmd,
    make_imem_cmd,
    make_stream_en_cmd,
)

CYCLE_NS = 20
US = 50  # cycles per microsecond at 50 MHz

class PipelinedLockstep(LockstepHarness):
    """`LockstepHarness` with the comparison against the Lean model batched: every cycle's inputs
    go to `plumb-golden` at once, and its outputs are read and compared with the RTL's every
    `BATCH` cycles (and at the end of every `run`), instead of waiting for a round trip each
    cycle. Same check, same cycle reported on a divergence; the far-end models only ever see the
    RTL's pins, so nothing they do depends on the comparison being immediate."""

    BATCH = 1024

    def __init__(self, dut):
        super().__init__(dut)
        self.pending: List[Tuple[int, int, int, int, Tuple[int, int, int]]] = []

    async def step(self, rst_n: int, ui_in: int, uio_in: int) -> Tuple[int, int, int]:
        d = self.dut
        d.ena.value = 1
        d.rst_n.value = rst_n
        d.ui_in.value = ui_in & 0xFF
        d.uio_in.value = uio_in & 0xFF
        await RisingEdge(d.clk)
        await Timer(1, unit="ns")
        pins = (int(d.uo_out.value), int(d.uio_out.value), int(d.uio_oe.value))
        if self.proc is not None:
            self.proc.stdin.write(f"{rst_n} {ui_in & 0xFF:02x} {uio_in & 0xFF:02x}\n")
            self.pending.append((self.cycle, rst_n, ui_in & 0xFF, uio_in & 0xFF, pins))
            if len(self.pending) >= self.BATCH:
                self.flush()
        if self.capture is not None:
            self.capture.append((ui_in & 0xFF, uio_in & 0xFF) + pins)
        self.cycle += 1
        return pins

    def flush(self) -> None:
        if self.proc is None or not self.pending:
            return
        self.proc.stdin.flush()
        pending, self.pending = self.pending, []
        for cyc, rst_n, ui_in, uio_in, rtl in pending:
            line = self.proc.stdout.readline().strip()
            if not line:
                raise RuntimeError(f"plumb-golden exited unexpectedly at cycle {cyc}: {self.proc.stderr.read()}")
            gold = tuple(int(x, 16) for x in line.split())
            assert rtl == gold, (
                f"LOCKSTEP DIVERGENCE at cycle {cyc} (rst_n={rst_n}, ui_in=0x{ui_in:02x}, uio_in=0x{uio_in:02x}):\n"
                f"  RTL:    uo_out=0x{rtl[0]:02x} uio_out=0x{rtl[1]:02x} uio_oe=0x{rtl[2]:02x}\n"
                f"  Lean 4: uo_out=0x{gold[0]:02x} uio_out=0x{gold[1]:02x} uio_oe=0x{gold[2]:02x}"
            )

    async def send_cmd(self, word: int) -> int:
        r = await super().send_cmd(word)
        self.flush()
        return r

    def close(self) -> None:
        try:
            self.flush()
        finally:
            super().close()


Pins = Tuple[int, int, int]  # uo_out, uio_out, uio_oe after a cycle
Peer = Callable[[int, int, int, int], Tuple[int, int]]  # (t, uo, uio_out, uio_oe) -> (ui, uio_in)


def program(name: str, patch: Optional[Dict[int, int]] = None) -> List[int]:
    words = plumb_asm.assemble((PROG_DIR / f"{name}.pasm").read_text())
    for a, w in (patch or {}).items():
        words[a] = w
    return words


def asm1(line: str) -> int:
    """Encode one instruction (for tests that patch a rate word)."""
    return plumb_asm.assemble(line)[0]


async def boot(dut, lanes: Dict[int, str], host: Optional[Dict[int, Sequence[int]]] = None,
               stream: bool = False, patch: Optional[Dict[int, Dict[int, int]]] = None) -> "PipelinedLockstep":
    """Reset the chip, load `lanes` {lane: program name}, queue `host` bytes in each lane's FIFO
    (at most 4), optionally enable streaming mode, and start the lanes."""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = PipelinedLockstep(dut)
    await h.reset()
    for lane, name in lanes.items():
        for addr, w in enumerate(program(name, (patch or {}).get(lane))):
            await h.send_cmd(make_imem_cmd(lane, addr, w))
    for lane, data in (host or {}).items():
        assert len(data) <= 4, "the host FIFO is 4 deep"
        for b in data:
            await h.send_cmd(make_host_rx_cmd(lane, b))
    if stream:
        await h.send_cmd(make_stream_en_cmd(True))
    mask = sum(1 << l for l in lanes)
    await h.send_cmd(make_lane_en_cmd(mask))
    return h


def push_schedule(lane: int, data: Sequence[int], first: int, spacing: int) -> Dict[int, int]:
    """Streaming-mode pushes: byte i of `data` starts at cycle first + i * spacing.
    Returns {cycle: ui_in bits 6..5} for the push words (64 cycles each)."""
    assert spacing >= 64
    out: Dict[int, int] = {}
    for i, b in enumerate(data):
        at = first + i * spacing
        for k, v in enumerate(encode_stream_spi_word_cycles(make_host_rx_cmd(lane, b), 0)):
            out[at + k] = v
    return out


async def run(h: LockstepHarness, cycles: int, peer: Optional[Peer] = None,
              pushes: Optional[Dict[int, int]] = None, ui: int = 0, uio_in: int = 0) -> List[Pins]:
    """Run the lanes for `cycles` cycles. `peer` sees the pins after each cycle and returns the
    (ui_in[4:0], uio_in) the far end drives for the next one; `pushes` overlays streaming host
    pushes on ui_in[6:5]. Returns the pins after every cycle."""
    out: List[Pins] = []
    pushes = pushes or {}
    for t in range(cycles):
        v = (ui & 0x1F) | (pushes.get(t, 0) & 0x60)
        pins = await h.step(1, v, uio_in)
        out.append(pins)
        if peer is not None:
            ui, uio_in = peer(t, *pins)
    h.flush()
    return out


def bit(trace: List[Pins], src: str, k: int) -> List[int]:
    """One output bit of a trace: src = 'uo' or 'uio' (uio_out), or 'oe' (uio_oe)."""
    idx = {"uo": 0, "uio": 1, "oe": 2}[src]
    return [(p[idx] >> k) & 1 for p in trace]


def runs(wave: Sequence[int]) -> List[Tuple[int, int, int]]:
    """(level, start, length) of each run of equal samples."""
    out = []
    i = 0
    while i < len(wave):
        j = i
        while j < len(wave) and wave[j] == wave[i]:
            j += 1
        out.append((wave[i], i, j - i))
        i = j
    return out


def edges(wave: Sequence[int], start: int = 1) -> List[int]:
    return [t for t in range(max(1, start), len(wave)) if wave[t] != wave[t - 1]]


def uart_decode(wave: Sequence[int], period: float, nbits: int = 8, parity: Optional[str] = None,
                stops: int = 1, idle: int = 1, start: int = 0, end: Optional[int] = None,
                tol: float = 0.0) -> List[dict]:
    """Independent asynchronous-serial receiver: finds each start edge, samples every bit at its
    centre, LSB first, checks the parity ('even'/'odd') and that every stop bit is idle. Also
    checks every edge inside a frame lies within `tol` bit periods of the bit grid set by the
    start edge. Returns frames {t, value, parity_ok}. `idle` is the line's idle level."""
    out: List[dict] = []
    end = len(wave) if end is None else end
    nfr = 1 + nbits + (1 if parity else 0) + stops
    i = max(1, start)
    while i < end:
        if wave[i - 1] == idle and wave[i] != idle:
            s = i
            assert int(s + (nfr - 0.5) * period) < len(wave), f"UART frame at {s} runs off the trace"
            samp = lambda k: wave[int(s + (k + 0.5) * period)] ^ (1 - idle)  # noqa: E731
            assert samp(0) == 0, f"UART start bit not low at its centre ({s})"
            val = sum(samp(1 + k) << k for k in range(nbits))
            pok = True
            if parity:
                p = samp(1 + nbits)
                ones = bin(val).count("1") + p
                pok = (ones % 2 == 0) if parity == "even" else (ones % 2 == 1)
            for k in range(stops):
                st = 1 + nbits + (1 if parity else 0) + k
                assert samp(st) == 1, f"UART stop bit {k} low at frame {s}"
            fe = int(s + nfr * period - period / 2)
            for e in range(s + 1, fe):
                if wave[e] != wave[e - 1]:
                    off = (e - s) / period
                    assert abs(off - round(off)) <= tol + 1e-9, f"UART edge at {e} off the bit grid ({off:.3f})"
            out.append({"t": s, "value": val, "parity_ok": pok})
            i = fe
            continue
        i += 1
    return out
