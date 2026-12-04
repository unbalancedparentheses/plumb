"""
Reusable stimulus generator for one input line under timing impairments (`line_stim.py`).

A transmitter is described by the symbols it sends: a list of `(level, length)` segments, the
length in nominal unit intervals (UI). `render` turns them into the level the chip sees on each
clock cycle (20 ns at 50 MHz) after applying:

- frequency error `freq_err` (fraction; +0.01 = the transmitter is 1 % fast, so every UI lasts
  `ui / 1.01` cycles; `ppm(x)` and `pct(x)` convert);
- random per-edge jitter, uniform (`jitter_uniform` = peak, each edge moved by U(-a, +a) cycles)
  and/or Gaussian (`jitter_gauss` = sigma in cycles), drawn independently for every edge;
- duty-cycle distortion `dcd` (cycles): rising edges (to a higher level) are `dcd/2` late and
  falling edges `dcd/2` early, so a high level is `dcd` shorter and a low one `dcd` longer;
- optional glitches: Poisson-distributed pulses of the opposite level (`glitch_rate` per cycle,
  `glitch_width` cycles wide, at a random real start time).

Edge times are real numbers. Sub-cycle timing is modelled by the sample grid: the chip samples
the line once per clock, and an edge at real time `t` is first seen on cycle `ceil(t)` (the line
is sampled at the end of cycle `c`, as in the verified timing checker, `lean/Plumb/Timing/`, whose
receiver theorem takes "cycle `c` sees the level at time `c`"). If jitter pushes an edge before the
previous one, the pulse between them collapses to zero width and disappears, as it would on a
wire; a glitch narrower than a cycle may or may not be seen, depending on where it falls.

Pure Python, no cocotb: the generator is unit-checked by `self_check()` (run this file).
"""

from __future__ import annotations

import math
import random
from dataclasses import dataclass, field
from typing import Callable, List, Optional, Sequence, Tuple

CYCLE_NS = 20.0  # 50 MHz design clock

Segment = Tuple[int, float]  # (level, length in UI)


def ppm(x: float) -> float:
    return x * 1e-6


def pct(x: float) -> float:
    return x * 1e-2


@dataclass(frozen=True)
class Impairment:
    freq_err: float = 0.0
    jitter_uniform: float = 0.0
    jitter_gauss: float = 0.0
    dcd: float = 0.0
    glitch_rate: float = 0.0
    glitch_width: float = 1.0

    def label(self) -> str:
        parts = [f"f{self.freq_err * 100:+.3f}%"]
        if self.jitter_uniform:
            parts.append(f"ju{self.jitter_uniform:g}")
        if self.jitter_gauss:
            parts.append(f"jg{self.jitter_gauss:g}")
        if self.dcd:
            parts.append(f"dcd{self.dcd:g}")
        if self.glitch_rate:
            parts.append(f"gl{self.glitch_rate:g}x{self.glitch_width:g}")
        return " ".join(parts)


@dataclass
class Rendered:
    samples: List[int]  # level seen on each cycle
    frame_starts: List[float] = field(default_factory=list)  # ideal (unjittered) start time of each frame
    frame_ends: List[float] = field(default_factory=list)  # ideal end time of each frame (before its gap)
    edges: List[Tuple[float, int]] = field(default_factory=list)  # (impaired time, new level)
    glitches: int = 0


def default_rising(prev: int, new: int) -> bool:
    return new > prev


def render(
    frames: Sequence[Sequence[Segment]],
    ui: float,
    imp: Impairment,
    rng: random.Random,
    idle: int,
    lead_ui: float = 2.0,
    gap_ui: float = 0.0,
    tail_ui: float = 2.0,
    gap_level: Optional[int] = None,
    rising: Callable[[int, int], bool] = default_rising,
    glitch_level: Optional[Callable[[int], int]] = None,
) -> Rendered:
    """Render `frames` back to back, `gap_ui` of `gap_level` (default `idle`) between them,
    `lead_ui` of idle before the first and `tail_ui` after the last. `ui` is the nominal UI in
    cycles; the transmitter's actual UI is `ui / (1 + imp.freq_err)`."""
    tx_ui = ui / (1.0 + imp.freq_err)
    gap_level = idle if gap_level is None else gap_level
    segs: List[Segment] = [(idle, lead_ui)]
    starts_ui: List[float] = []
    ends_ui: List[float] = []
    pos = lead_ui
    for i, fr in enumerate(frames):
        if i and gap_ui > 0:
            segs.append((gap_level, gap_ui))
            pos += gap_ui
        starts_ui.append(pos)
        for lvl, n in fr:
            segs.append((lvl, n))
            pos += n
        ends_ui.append(pos)
    segs.append((idle, tail_ui))
    pos += tail_ui
    total = int(math.ceil(pos * tx_ui)) + 1

    # Ideal edges, then impairments.
    edges: List[Tuple[float, int]] = []
    level = idle
    t = 0.0
    for lvl, n in segs:
        if lvl != level:
            edges.append((t * tx_ui, lvl))
        level = lvl
        t += n
    out: List[Tuple[float, int]] = []
    prev_level, prev_t = idle, -math.inf
    for te, lvl in edges:
        d = 0.0
        if imp.jitter_uniform:
            d += rng.uniform(-imp.jitter_uniform, imp.jitter_uniform)
        if imp.jitter_gauss:
            d += rng.gauss(0.0, imp.jitter_gauss)
        if imp.dcd:
            d += imp.dcd / 2 if rising(prev_level, lvl) else -imp.dcd / 2
        tj = max(te + d, prev_t)  # a pulse squeezed below zero width vanishes
        out.append((tj, lvl))
        prev_level, prev_t = lvl, tj

    # Sample: cycle c sees the last edge with ceil(t) <= c.
    samples = [idle] * total
    level, k = idle, 0
    for c in range(total):
        while k < len(out) and math.ceil(out[k][0]) <= c:
            level = out[k][1]
            k += 1
        samples[c] = level

    n_glitch = 0
    if imp.glitch_rate > 0:
        flip = glitch_level or (lambda v: v ^ 1)
        t = rng.expovariate(imp.glitch_rate)
        while t < total:
            a, b = math.ceil(t), math.ceil(t + imp.glitch_width)
            for c in range(max(a, 0), min(b, total)):
                samples[c] = flip(samples[c])
            n_glitch += 1
            t += rng.expovariate(imp.glitch_rate)

    return Rendered(
        samples=samples,
        frame_starts=[s * tx_ui for s in starts_ui],
        frame_ends=[e * tx_ui for e in ends_ui],
        edges=out,
        glitches=n_glitch,
    )


# ---------------------------------------------------------------------------------------------
# Frame builders (segments in UI)
# ---------------------------------------------------------------------------------------------


def uart_8n1(byte: int, stop: int = 1) -> List[Segment]:
    return [(0, 1)] + [((byte >> k) & 1, 1) for k in range(8)] + [(1, stop)]


def manchester_bits(bits: Sequence[int]) -> List[Segment]:
    """IEEE 802.3 Manchester: bit b is (~b, b), half a UI each."""
    segs: List[Segment] = []
    for b in bits:
        segs += [(b ^ 1, 0.5), (b, 0.5)]
    return segs


def bytes_lsb_first(data: Sequence[int]) -> List[int]:
    return [(d >> k) & 1 for d in data for k in range(8)]


USB_J, USB_K, USB_SE0 = 0x2, 0x1, 0x0  # uio_in[1:0] = {D-, D+}


def usb_ls_packet(pid: int, body: Sequence[int]) -> List[Segment]:
    """Low-speed USB packet on {D-, D+}: SYNC, PID, body (LSB first, NRZI, bit stuffing after six
    ones), EOP = 2 UI SE0 + 1 UI J. The J idle before it is the previous packet's or the lead."""
    nrzi = 1
    ones = 0
    syms: List[int] = []
    for idx, b in enumerate([0x80, pid] + list(body)):
        for k in range(8):
            bit = (b >> k) & 1
            if bit == 0:
                nrzi ^= 1
                ones = 0
            else:
                ones += 1
            syms.append(USB_J if nrzi else USB_K)
            if idx >= 1 and ones == 6:
                nrzi ^= 1
                ones = 0
                syms.append(USB_J if nrzi else USB_K)
    syms += [USB_SE0, USB_SE0, USB_J]
    return [(s, 1) for s in syms]


def usb_glitch(level: int) -> int:
    """A glitch on a differential pair swaps J and K (and turns SE0 into K)."""
    return USB_K if level != USB_K else USB_J


# ---------------------------------------------------------------------------------------------
# Self check
# ---------------------------------------------------------------------------------------------


def self_check() -> None:
    rng = random.Random(1)
    # Clean: 8 cycles per UI, frame of 10 UI starts at 2 UI lead -> START edge at cycle 16.
    r = render([uart_8n1(0x55)], 8.0, Impairment(), rng, idle=1)
    s = r.samples
    assert s[15] == 1 and s[16] == 0 and s[23] == 0 and s[24] == 1 and s[32] == 0, s[:40]
    assert r.frame_starts == [16.0] and r.frame_ends == [96.0]
    # 1 % fast: UI = 8 / 1.01; START edge at 15.84 -> first seen on cycle 16, frame end 95.05.
    r = render([uart_8n1(0x55)], 8.0, Impairment(freq_err=pct(1)), rng, idle=1)
    assert abs(r.frame_ends[0] - 80 / 1.01 - 16 / 1.01) < 1e-9
    assert r.samples[15] == 1 and r.samples[16] == 0
    # DCD 2: high pulses 2 cycles shorter (0x55 = alternating), low ones 2 longer.
    r = render([uart_8n1(0x55)], 8.0, Impairment(dcd=2.0), rng, idle=1)
    runs = []
    for v in r.samples:
        if runs and runs[-1][0] == v:
            runs[-1][1] += 1
        else:
            runs.append([v, 1])
    assert [n for v, n in runs[1:-1] if v == 1] == [6] * 4 and [n for v, n in runs[1:-1] if v == 0] == [10] * 5, runs
    # Uniform jitter bounded: every edge within +-a of the ideal one, then rounded up.
    imp = Impairment(jitter_uniform=1.5)
    r = render([uart_8n1(b) for b in range(16)], 8.0, imp, rng, idle=1)
    ideal = render([uart_8n1(b) for b in range(16)], 8.0, Impairment(), rng, idle=1)
    assert len(r.edges) == len(ideal.edges)
    assert all(abs(a[0] - b[0]) <= 1.5 + 1e-9 for a, b in zip(r.edges, ideal.edges))
    # Gaussian jitter: sample sigma close to the requested one.
    r = render([uart_8n1(0x55)] * 400, 8.0, Impairment(jitter_gauss=0.7), rng, idle=1)
    ideal = render([uart_8n1(0x55)] * 400, 8.0, Impairment(), rng, idle=1)
    d = [a[0] - b[0] for a, b in zip(r.edges, ideal.edges)]
    sd = math.sqrt(sum(x * x for x in d) / len(d))
    assert 0.65 < sd < 0.75, sd
    # Glitches: roughly rate * length of them.
    r = render([uart_8n1(0xFF)] * 200, 8.0, Impairment(glitch_rate=0.01, glitch_width=2), rng, idle=1)
    assert 0.6 * 0.01 * len(r.samples) < r.glitches < 1.4 * 0.01 * len(r.samples)
    # USB packet: SYNC is KJKJKJKK, ends with SE0 SE0 J.
    p = usb_ls_packet(0x2D, [0x00, 0x10])
    assert [v for v, _ in p[:8]] == [USB_K, USB_J] * 3 + [USB_K, USB_K]
    assert [v for v, _ in p[-3:]] == [USB_SE0, USB_SE0, USB_J]
    print("line_stim self check: PASS")


if __name__ == "__main__":
    self_check()
