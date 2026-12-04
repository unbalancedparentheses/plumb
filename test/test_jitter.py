"""
Receive margin under jitter (`test_jitter.py`): every Plumb program that receives an asynchronous
input line, driven by `line_stim.py` with frequency error, per-edge jitter, duty-cycle distortion
and glitches, frames back to back at the minimum legal gap, with the Lean golden model in
lockstep on every cycle (`LockstepHarness`).

Receivers:
- `uart_rx.pasm` (lane 0, `ui_in[0]`), 8N1 at 8 cycles/bit, no gap between frames.
- `manchester_rx.pasm` (lane 0, `ui_in[0]`), 16 cycles/bit, frames as `manchester_tx.pasm`
  sends them back to back (SOF pulse, 8 Manchester bits, 5 cycles low).
- `eth_10baset_rx_bridge.pasm` (lane 0), Manchester at 50 cycles/bit, 6-byte frame + CRC-32
  check; one frame per run of the program (it ends in a halt loop), soft reset in between.
- `usb_ls_rx.pasm` (lane 2, `uio_in[1:0]` = {D-, D+}), host-to-device low-speed packets,
  1.5 Mbit/s nominal (33.33 cycles/bit; the firmware samples every 33 cycles), with the USB
  minimum inter-packet gap of 2 bit times between packets.

How errors are counted. A publication is observed without disturbing the line: the receiver's
`EVTOUT` wakes an observer program on lane 1 that pulses `uo_out[4]` low for one cycle, and the
harness then spends one cycle in `cfg_mode` reading the receiver's `HOST_TX` (the lanes are
halted on that cycle and the stimulus is not advanced, so the receiver sees an unbroken line).
USB has no event for most PIDs, so its `HOST_TX` is read at the end of each packet instead
(consecutive PIDs differ, so a lost packet leaves a stale, wrong value). Each frame owns the
publications in a window after its start; a frame is OK if it owns exactly one with the right
byte. Bit errors are counted on the published byte of received frames; a lost frame counts as a
frame error (and its bits are not in the BER denominator).

`JITTER_GRID=fast` (default; part of `make test`) runs a few points and asserts the expected
outcome; `JITTER_GRID=full` (`make jitter-sweep`) runs the whole grid and, with `JITTER_OUT`
set, writes `<receiver>.json` there for `scripts/jitter_report.py`.
"""

from __future__ import annotations

import json
import os
import random
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import cocotb
from cocotb.clock import Clock

import line_stim as ls
from line_stim import Impairment, pct
from test_plumb import PROG_DIR, LockstepHarness, eth_crc32_residue, plumb_asm
from rp2350_loader import (
    make_imem_cmd,
    make_lane_en_cmd,
    make_readback_lane_cmd,
    make_soft_reset_cmd,
)

FULL = os.environ.get("JITTER_GRID", "fast") == "full"
OUT_DIR = os.environ.get("JITTER_OUT")
ONLY = set(filter(None, os.environ.get("JITTER_RX", "").split(",")))
# Run only these series of the full grid and merge them into an existing <receiver>.json.
ONLY_SERIES = set(filter(None, os.environ.get("JITTER_SERIES", "").split(",")))
SEED = int(os.environ.get("JITTER_SEED", "2026"))

N_KEY = int(os.environ.get("JITTER_N_KEY", "1000"))  # frames at the points that matter
N_GRID = int(os.environ.get("JITTER_N_GRID", "100"))  # frames at the other grid points


def fast_n(n: int) -> int:
    """Frames per point in the fast suite (JITTER_FAST_N overrides, for one-off runs)."""
    return int(os.environ.get("JITTER_FAST_N", n))

OBSERVER = """
        SETOE   0x1, 0x1
        SETPIN  0x1, 0x1
obs:
        WAITEVT 0, {mask}
        SETPIN  0x0, 0x1
        SETPIN  0x1, 0x1
        JMP     obs
"""


@dataclass
class Point:
    rx: str
    freq_err: float
    jitter_uniform: float = 0.0
    jitter_gauss: float = 0.0
    dcd: float = 0.0
    glitch_rate: float = 0.0
    glitch_width: float = 1.0
    gap_ui: Optional[float] = None
    n: int = 0
    ok: int = 0
    lost: int = 0
    bad: int = 0
    spurious: int = 0
    bit_errors: int = 0
    bits: int = 0
    glitches: int = 0
    cycles: int = 0
    key: bool = False
    series: str = "grid"
    expect_fail: bool = False  # fast suite only: a known failure, see docs/JITTER.md

    @property
    def frame_errors(self) -> int:
        return self.n - self.ok

    def imp(self) -> Impairment:
        return Impairment(self.freq_err, self.jitter_uniform, self.jitter_gauss, self.dcd,
                          self.glitch_rate, self.glitch_width)

    def line(self) -> str:
        return (f"{self.rx:10s} {self.series:7s} f={self.freq_err * 100:+7.3f}% ju={self.jitter_uniform:4.2f} "
                f"jg={self.jitter_gauss:4.2f} dcd={self.dcd:4.2f} gl={self.glitch_rate:g}x{self.glitch_width:g} "
                f"gap={self.gap_ui} n={self.n:4d} ok={self.ok:4d} lost={self.lost} bad={self.bad} "
                f"spur={self.spurious} biterr={self.bit_errors}/{self.bits}")


def score(p: Point, pubs: List[Tuple[int, int]], starts: Sequence[float], data: Sequence[int],
          w0: float, frame_len: float) -> None:
    """Assign each publication (cycle, byte) to the frame whose window [start + w0, next start
    + w0) holds it, then count. Publications before the first window are spurious."""
    owned: List[List[int]] = [[] for _ in data]
    for c, b in pubs:
        i = None
        for k in range(len(starts) - 1, -1, -1):
            if c >= starts[k] + w0:
                i = k
                break
        if i is None or (i == len(starts) - 1 and c >= starts[i] + w0 + frame_len):
            p.spurious += 1
            continue
        owned[i].append(b)
    for d, got in zip(data, owned):
        p.n += 1
        if not got:
            p.lost += 1
            continue
        p.bits += 8
        p.bit_errors += bin(got[0] ^ d).count("1")
        if len(got) == 1 and got[0] == d:
            p.ok += 1
        else:
            p.bad += 1
            p.spurious += len(got) - 1


class Rig:
    """One lockstep harness per receiver, reused across grid points (soft reset in between)."""

    def __init__(self, dut):
        self.dut = dut
        self.h = LockstepHarness(dut)

    async def load_words(self, lane: int, words: Sequence[int]) -> None:
        for addr, inst in enumerate(words):
            await self.h.send_cmd(make_imem_cmd(lane, addr, inst))

    async def load(self, lane: int, name: str) -> None:
        await self.load_words(lane, plumb_asm.assemble((PROG_DIR / name).read_text()))

    async def observer(self, lane: int, mask: int) -> None:
        await self.load_words(lane, plumb_asm.assemble(OBSERVER.format(mask=mask)))

    async def soft_reset(self) -> None:
        await self.h.send_cmd(make_soft_reset_cmd())

    async def peek(self) -> int:
        """One cycle in cfg_mode: lanes halted, uo_out = HOST_TX of the readback lane."""
        uo, _, _ = await self.h.step(1, 0x80, 0x00)
        return uo

    async def run_observed(self, samples: Sequence[int], drive: Callable[[int], Tuple[int, int]],
                           obs_bit: int) -> List[Tuple[int, int]]:
        """Play the line; on each observer pulse (uo_out[obs_bit] low), read HOST_TX."""
        pubs: List[Tuple[int, int]] = []
        armed = False
        for c, v in enumerate(samples):
            ui, uio = drive(v)
            uo, _, _ = await self.h.step(1, ui, uio)
            if (uo >> obs_bit) & 1:
                armed = True
            elif armed:
                pubs.append((c, await self.peek()))
        return pubs


def write_results(rx: str, points: List[Point], meta: dict) -> None:
    if not OUT_DIR:
        return
    out = Path(OUT_DIR)
    out.mkdir(parents=True, exist_ok=True)
    rows = []
    for p in points:
        d = asdict(p)
        d["frame_errors"] = p.frame_errors
        rows.append(d)
    f = out / f"{rx}.json"
    if ONLY_SERIES and f.exists():
        old = json.loads(f.read_text())
        rows = [r for r in old["points"] if r["series"] not in ONLY_SERIES] + rows
        meta = dict(old["meta"], merged={k: meta[k] for k in ("seconds", "lockstep_cycles")},
                    merged_series=sorted(ONLY_SERIES))
    (out / f"{rx}.json").write_text(json.dumps({"rx": rx, "meta": meta, "points": rows}, indent=1))


def wanted(rx: str) -> bool:
    return not ONLY or rx in ONLY


def fgrid(lo: float, hi: float, step: float) -> List[float]:
    n = int(round((hi - lo) / step))
    return [round(lo + k * step, 6) for k in range(n + 1)]


def full_grid(freqs_pct: List[float], jits: List[float], key: Callable[[float, float], bool]) -> List[Tuple[float, float, int, bool]]:
    return [(f, j, N_KEY if key(f, j) else N_GRID, key(f, j)) for j in jits for f in freqs_pct]


# =============================================================================================
# UART RX
# =============================================================================================

UART_UI = 8.0
UART_PROVED_LO, UART_PROVED_HI = 23 / 3, 17 / 2  # firmware/timing/contracts.json, cycles per bit
# As frequency error (transmitter rate / receiver rate - 1): P = 8 / (1 + f).
UART_F_FAST = UART_UI / UART_PROVED_LO - 1  # +4.348 %
UART_F_SLOW = UART_UI / UART_PROVED_HI - 1  # -5.882 %


async def uart_setup(rig: Rig) -> None:
    await rig.h.reset()
    await rig.load(0, "uart_rx.pasm")
    await rig.observer(1, 1)  # uart_rx: EVTOUT 1 after HOST_TX
    await rig.h.send_cmd(make_readback_lane_cmd(0))
    await rig.h.send_cmd(make_lane_en_cmd(0b0011))


async def uart_point(rig: Rig, p: Point, rng: random.Random) -> Point:
    await rig.soft_reset()
    data = [rng.randrange(256) for _ in range(p.n)]
    r = ls.render([ls.uart_8n1(b) for b in data], UART_UI, p.imp(), rng, idle=1, lead_ui=3,
                  gap_ui=0.0, tail_ui=12)
    pubs = await rig.run_observed(r.samples, lambda v: (v & 1, 0x00), 4)
    n = p.n
    p.n = 0
    score(p, pubs, r.frame_starts, data, w0=40, frame_len=10 * UART_UI / (1 + p.freq_err))
    assert p.n == n
    p.glitches = r.glitches
    p.cycles = len(r.samples)
    return p


def uart_points() -> List[Point]:
    if not FULL:
        return [
            Point("uart_rx", 0.0, n=fast_n(40), key=True),
            Point("uart_rx", UART_F_FAST, n=fast_n(40), key=True),
            Point("uart_rx", UART_F_SLOW, n=fast_n(40), key=True),
            Point("uart_rx", pct(2), jitter_uniform=1.0, n=fast_n(40)),
            Point("uart_rx", pct(-2), jitter_uniform=1.0, n=fast_n(40)),
        ]
    pts: List[Point] = []
    freqs = fgrid(-8, 7, 0.5)
    jits = [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0]

    def key(f, j):
        return j in (0.0, 1.0) and f in (-3.0, -2.0, 0.0, 2.0, 3.0)

    for f, j, n, k in full_grid(freqs, jits, key):
        pts.append(Point("uart_rx", pct(f), jitter_uniform=j, n=n, key=k))
    # The proved range's corners, exactly, and just outside it.
    for f in (UART_F_FAST, UART_F_SLOW):
        pts.append(Point("uart_rx", f, n=N_KEY, key=True, series="proved"))
    for f in (UART_F_FAST + pct(0.25), UART_F_SLOW - pct(0.25)):
        pts.append(Point("uart_rx", f, n=N_KEY, key=True, series="proved"))
    pts += impairment_series("uart_rx", [0.0, pct(2), pct(-2)], UART_UI)
    return pts


def impairment_series(rx: str, freqs: List[float], ui: float, n_key: int = N_KEY,
                      gap_ui: Optional[float] = None) -> List[Point]:
    """Gaussian jitter (sigma 1/32 .. 3/16 UI), duty-cycle distortion (1/8 .. 3/4 UI) and
    glitches (1 per 1000 cycles; 0.5, 1 and 2 cycles wide) at a few frequency errors."""
    pts: List[Point] = []
    sc = ui / 8.0
    for f in freqs:
        for s in (0.25, 0.5, 0.75, 1.0, 1.5):
            pts.append(Point(rx, f, jitter_gauss=round(s * sc, 3), n=n_key if f == 0 else N_GRID,
                             gap_ui=gap_ui, series="gauss"))
    for d in (1.0, 2.0, 3.0, 4.0, 6.0):
        pts.append(Point(rx, 0.0, dcd=round(d * sc, 3), n=N_GRID, gap_ui=gap_ui, series="dcd"))
    for w in (0.5, 1.0, 2.0):
        pts.append(Point(rx, 0.0, glitch_rate=1e-3, glitch_width=w, n=N_GRID, gap_ui=gap_ui, series="glitch"))
    return pts


# =============================================================================================
# Manchester RX (manchester_rx.pasm, 16 cycles/bit)
# =============================================================================================

MAN_UI = 16.0
# manchester_tx.pasm back to back (measured on the golden model): SOF high 8, low 12, 8 bits of
# 8 + 8 cycles, the last half-bit stretched by 3 cycles, then 5 cycles low before the next SOF.
MAN_SOF = [(1, 0.5), (0, 0.75)]
MAN_TAIL_STRETCH = 3 / 16
MAN_GAP_UI = 5 / 16


def man_frame(b: int) -> List[ls.Segment]:
    segs = MAN_SOF + ls.manchester_bits(ls.bytes_lsb_first([b]))
    lvl, n = segs[-1]
    segs[-1] = (lvl, n + MAN_TAIL_STRETCH)
    return segs


async def man_setup(rig: Rig) -> None:
    await rig.h.reset()
    await rig.load(0, "manchester_rx.pasm")
    await rig.observer(1, 2)  # manchester_rx: EVTOUT 2
    await rig.h.send_cmd(make_readback_lane_cmd(0))
    await rig.h.send_cmd(make_lane_en_cmd(0b0011))


async def man_point(rig: Rig, p: Point, rng: random.Random) -> Point:
    await rig.soft_reset()
    data = [rng.randrange(256) for _ in range(p.n)]
    gap = MAN_GAP_UI if p.gap_ui is None else p.gap_ui
    r = ls.render([man_frame(b) for b in data], MAN_UI, p.imp(), rng, idle=0, lead_ui=2,
                  gap_ui=gap, tail_ui=12)
    pubs = await rig.run_observed(r.samples, lambda v: (v & 1, 0x00), 4)
    n = p.n
    p.n = 0
    flen = (9.25 + MAN_TAIL_STRETCH + gap) * MAN_UI / (1 + p.freq_err)
    score(p, pubs, r.frame_starts, data, w0=100, frame_len=flen)
    assert p.n == n
    p.glitches, p.cycles = r.glitches, len(r.samples)
    return p


def man_points() -> List[Point]:
    if not FULL:
        return [
            # Back to back, as manchester_tx sends (lost before the re-arm fix, docs/JITTER.md).
            Point("man_rx", 0.0, n=fast_n(30), key=True),
            Point("man_rx", pct(1.5), jitter_uniform=1.0, n=fast_n(30)),
            Point("man_rx", pct(-1), jitter_uniform=1.0, n=fast_n(30)),
        ]
    pts: List[Point] = []
    freqs = fgrid(-6, 6, 0.5)
    jits = [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0]

    def key(f, j):
        return f == 0.0 and j in (0.0, 1.0)

    for f, j, n, k in full_grid(freqs, jits, key):
        pts.append(Point("man_rx", pct(f), jitter_uniform=j, n=n, key=k))
    pts += impairment_series("man_rx", [0.0], MAN_UI)
    return pts


# =============================================================================================
# 10BASE-T-style Manchester RX + CRC-32 (eth_10baset_rx_bridge.pasm, 50 cycles/bit)
# =============================================================================================

ETH_UI = 50.0
# IEEE 802.3 14.3.1.3.1: a 10BASE-T receiver accepts 13.5 ns of edge jitter (wide pulses 73..127
# ns, narrow 23..77 ns) on a 100 ns bit; transmitter rate 10 Mb/s +-0.01 %. In UI: +-0.135 UI.
ETH_SPEC_JIT_UI = 13.5 / 100.0
ETH_SPEC_F = 1e-4


def eth_frame_bytes(rng: random.Random) -> List[int]:
    pay = [rng.randrange(256) | 1, rng.randrange(256)]  # byte 0 bit 0 = 1: the sync edge rises
    crc = 0xFFFFFFFF
    for byte in pay:
        for bit in range(8):
            fb = ((byte >> bit) & 1) ^ (crc & 1)
            crc >>= 1
            if fb:
                crc ^= 0xEDB88320
    fcs = (~crc) & 0xFFFFFFFF
    wire = pay + [(fcs >> (8 * k)) & 0xFF for k in range(4)]
    assert eth_crc32_residue(bytes(wire)) == 0xDEBB20E3
    return wire


async def eth_setup(rig: Rig) -> None:
    await rig.h.reset()
    await rig.load(0, "eth_10baset_rx_bridge.pasm")
    await rig.h.send_cmd(make_readback_lane_cmd(0))
    await rig.h.send_cmd(make_lane_en_cmd(0b0001))


async def eth_point(rig: Rig, p: Point, rng: random.Random) -> Point:
    """One frame per program run: soft reset, frame, then CRC_OK (uo_out[0]) and HOST_TX."""
    n, p.n = p.n, 0
    for _ in range(n):
        await rig.soft_reset()
        wire = eth_frame_bytes(rng)
        r = ls.render([ls.manchester_bits(ls.bytes_lsb_first(wire))], ETH_UI, p.imp(), rng,
                      idle=0, lead_ui=0.5, tail_ui=4)
        crc_ok = False
        for v in r.samples:
            uo, _, _ = await rig.h.step(1, v & 1, 0x00)
            crc_ok |= bool(uo & 1)
        got = await rig.peek()
        p.n += 1
        p.bits += 8
        p.bit_errors += bin(got ^ wire[1]).count("1")
        if crc_ok and got == wire[1]:
            p.ok += 1
        else:
            p.bad += 1
        p.glitches += r.glitches
        p.cycles += len(r.samples)
    return p


def eth_points() -> List[Point]:
    if not FULL:
        return [
            Point("eth_rx", 0.0, n=fast_n(4), key=True),
            # +-0.01 % with +-2.5 cycles (0.05 UI); the scaled 802.3 +-0.135 UI fails (docs/JITTER.md).
            Point("eth_rx", ETH_SPEC_F, jitter_uniform=2.5, n=fast_n(4), key=True),
            Point("eth_rx", -ETH_SPEC_F, jitter_uniform=2.5, n=fast_n(4), key=True),
        ]
    pts: List[Point] = []
    freqs = fgrid(-1.0, 1.0, 0.1)
    jits = [0.0, 2.5, 5.0, 6.75, 10.0, 12.5, 15.0]  # cycles; 6.75 = 13.5 ns scaled to 0.135 UI

    def key(f, j):
        return f == 0.0 and j in (0.0, 6.75)

    for f, j, n, k in full_grid(freqs, jits, key):
        # A frame here is ~2,500 cycles plus a soft reset: 30 frames off the key points.
        pts.append(Point("eth_rx", pct(f), jitter_uniform=j, n=N_KEY if k else max(N_GRID * 3 // 10, 1), key=k))
    for f in (ETH_SPEC_F, -ETH_SPEC_F):
        pts.append(Point("eth_rx", f, jitter_uniform=ETH_SPEC_JIT_UI * ETH_UI, n=N_KEY, key=True, series="spec"))
    pts += impairment_series("eth_rx", [0.0], ETH_UI, n_key=N_GRID)
    return pts


# =============================================================================================
# Low-speed USB, host to device (usb_ls_rx.pasm, lane 2)
# =============================================================================================

USB_UI = 50e6 / 1.5e6  # 33.33 cycles: the host's nominal 1.5 Mbit/s
USB_MIN_GAP_UI = 2.0  # USB 2.0 7.1.18.1: >= 2 bit times from the EOP's SE0-to-J to the next SYNC
# usb_encode: EOP ends with 1 UI of J, so a gap of g UI is g - 1 UI more of J after the packet.
USB_SPEC_F = pct(1.5)
USB_SPEC_EDGE_JIT = 3.8  # cycles: tUJR1 = 152 ns between transitions, split over two edges
# A stand-in for lane 3 (usb_ls_tx): answers the DATA0/IN events with "TX done" (event 4) so the
# receiver re-arms. The random PIDs avoid DATA0 and IN, so it only matters after a decode error.
USB_STUB = """
loop:
        WAITEVT 0, 0x3
        NOP     5
        EVTOUT  4
        JMP     loop
"""
USB_EVENT_PIDS = (0xC3, 0x69)


def usb_pid_stuffed(pid: int) -> bool:
    """True if the PID field itself would carry a stuff bit (six ones, counting the SYNC's final
    1). usb_ls_rx reads the PID as 8 raw NRZI-decoded bits without unstuffing; that is right for
    all 16 valid PIDs (none needs a stuff bit), so the random PIDs keep to such bytes."""
    ones = 1
    for k in range(8):
        ones = ones + 1 if (pid >> k) & 1 else 0
        if ones == 6:
            return True
    return False


def usb_token_body(rng: random.Random) -> List[int]:
    from test_plumb import usb_crc5_ref

    v = rng.randrange(1 << 11)
    w = v | (usb_crc5_ref(v) << 11)
    return [w & 0xFF, w >> 8]


async def usb_setup(rig: Rig) -> None:
    await rig.h.reset()
    await rig.load(2, "usb_ls_rx.pasm")
    await rig.load_words(3, plumb_asm.assemble(USB_STUB))
    await rig.h.send_cmd(make_readback_lane_cmd(2))
    await rig.h.send_cmd(make_lane_en_cmd(0b1100))


async def usb_point(rig: Rig, p: Point, rng: random.Random) -> Point:
    await rig.soft_reset()
    pids: List[int] = []
    while len(pids) < p.n:
        x = rng.randrange(256)
        if x in USB_EVENT_PIDS or usb_pid_stuffed(x) or (pids and x == pids[-1]):
            continue
        pids.append(x)
    frames = [ls.usb_ls_packet(x, usb_token_body(rng)) for x in pids]
    gap = USB_MIN_GAP_UI if p.gap_ui is None else p.gap_ui
    r = ls.render(frames, USB_UI, p.imp(), rng, idle=ls.USB_J, lead_ui=4, gap_ui=gap - 1,
                  tail_ui=6, glitch_level=ls.usb_glitch)
    # Read HOST_TX at the ideal start of each packet's EOP (the PID is long decoded by then).
    reads = {}
    for i, e in enumerate(r.frame_ends):
        reads[int(e - 3 * USB_UI / (1 + p.freq_err))] = i
    got: Dict[int, int] = {}
    for c, v in enumerate(r.samples):
        if c in reads:
            got[reads[c]] = await rig.peek()
        await rig.h.step(1, 0x00, v)
    p.n = 0
    for i, x in enumerate(pids):
        p.n += 1
        g = got[i]
        p.bits += 8
        p.bit_errors += bin(g ^ x).count("1")
        if g == x:
            p.ok += 1
        else:
            p.bad += 1
    p.glitches, p.cycles = r.glitches, len(r.samples)
    return p


def usb_points() -> List[Point]:
    if not FULL:
        return [
            # The minimum gap of 2 bit times (misread before the re-arm fix, docs/JITTER.md).
            Point("usb_rx", 0.0, gap_ui=USB_MIN_GAP_UI, n=fast_n(6), key=True),
            Point("usb_rx", USB_SPEC_F, jitter_uniform=2.0, gap_ui=USB_MIN_GAP_UI, n=fast_n(6)),
            Point("usb_rx", -USB_SPEC_F, jitter_uniform=2.0, gap_ui=USB_MIN_GAP_UI, n=fast_n(6)),
            # A slow host at the tUJR1 jitter (4.8 % lost before the sample-centring fix).
            Point("usb_rx", -USB_SPEC_F, jitter_uniform=USB_SPEC_EDGE_JIT, gap_ui=USB_MIN_GAP_UI, n=fast_n(20)),
        ]
    pts: List[Point] = []
    freqs = fgrid(-5, 5, 0.5)
    jits = [0.0, 2.0, 4.0, 6.0, 7.6, 10.0, 12.0]  # cycles; 7.6 = 152 ns

    def key(f, j):
        return f in (-1.5, 0.0, 1.5) and j in (0.0, 7.6)

    for f, j, n, k in full_grid(freqs, jits, key):
        pts.append(Point("usb_rx", pct(f), jitter_uniform=j, n=n, key=k))
    # USB 2.0 Table 7-10, tUJR1: a receiver accepts +-152 ns between consecutive transitions;
    # with independent per-edge jitter that is +-76 ns = +-3.8 cycles per edge.
    for f in (-USB_SPEC_F, pct(-1), 0.0, pct(1), USB_SPEC_F):
        pts.append(Point("usb_rx", f, jitter_uniform=USB_SPEC_EDGE_JIT, n=N_KEY, key=True, series="spec"))
    pts += impairment_series("usb_rx", [0.0], USB_UI, n_key=300)
    for g in (3.0, 4.0):
        pts.append(Point("usb_rx", 0.0, gap_ui=g, n=N_GRID, series="gap"))
    return pts


# =============================================================================================
# Driver
# =============================================================================================

RECEIVERS = {
    "uart_rx": (uart_setup, uart_point, uart_points),
    "man_rx": (man_setup, man_point, man_points),
    "eth_rx": (eth_setup, eth_point, eth_points),
    "usb_rx": (usb_setup, usb_point, usb_points),
}


async def sweep(dut, rx: str) -> List[Point]:
    setup, run, points = RECEIVERS[rx]
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    rig = Rig(dut)
    rng = random.Random(f"{SEED}-{rx}")
    done: List[Point] = []
    t0 = time.time()
    try:
        await setup(rig)
        for p in points():
            if ONLY_SERIES and p.series not in ONLY_SERIES:
                continue
            await run(rig, p, rng)
            dut._log.info(p.line())
            done.append(p)
    finally:
        rig.h.close()
    meta = {"seed": SEED, "grid": "full" if FULL else "fast", "seconds": round(time.time() - t0, 1),
            "lockstep_cycles": rig.h.cycle, "lockstep": rig.h.enable_golden}
    assert rig.h.enable_golden, "plumb-golden not built: the sweep must run in Lean lockstep"
    write_results(rx, done, meta)
    dut._log.info(f"{rx}: {len(done)} points, {sum(p.n for p in done)} frames, {rig.h.cycle} lockstep cycles, {meta['seconds']} s")
    return done


def check_fast(done: List[Point]) -> None:
    """Every fast point error-free, except the known failures, which must still fail."""
    bad = [p.line() for p in done if p.frame_errors and not p.expect_fail]
    assert not bad, f"frame errors: {bad}"
    fixed = [p.line() for p in done if p.expect_fail and not p.frame_errors]
    assert not fixed, f"known failure no longer fails (update the test and docs/JITTER.md): {fixed}"


@cocotb.test(skip=not wanted("uart_rx"))
async def test_jitter_uart_rx(dut):
    """UART RX receive margin: zero errors inside the verified checker's proved range."""
    done = await sweep(dut, "uart_rx")
    for p in done:
        inside = UART_F_SLOW - 1e-9 <= p.freq_err <= UART_F_FAST + 1e-9
        if inside and p.series in ("grid", "proved") and p.jitter_uniform == 0:
            assert p.frame_errors == 0, f"error inside the proved range: {p.line()}"
    if not FULL:
        check_fast(done)


@cocotb.test(skip=not wanted("man_rx"))
async def test_jitter_manchester_rx(dut):
    done = await sweep(dut, "man_rx")
    if not FULL:
        check_fast(done)


@cocotb.test(skip=not wanted("eth_rx"))
async def test_jitter_eth_rx(dut):
    done = await sweep(dut, "eth_rx")
    if not FULL:
        check_fast(done)


@cocotb.test(skip=not wanted("usb_rx"))
async def test_jitter_usb_ls_rx(dut):
    done = await sweep(dut, "usb_rx")
    if not FULL:
        check_fast(done)
