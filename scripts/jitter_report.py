#!/usr/bin/env python3
"""Margin tables and plots from the jitter sweep (`make jitter-sweep`).

Reads `<dir>/<receiver>.json` written by `test/test_jitter.py` (JITTER_GRID=full) and writes, for
each receiver, `docs/jitter/<receiver>.svg` (pass region in the frequency error x jitter plane, the
zero-error boundary and the spec box) and `docs/jitter/results.md` (the tables). No plotting
library: the SVG is written directly.

Usage: python3 scripts/jitter_report.py [build/jitter] [docs/jitter]
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent.parent

# Spec box per receiver: (freq error fraction, peak jitter in cycles, label). The jitter of a box is
# what the receiver must tolerate on every edge.
SPEC = {
    "uart_rx": {
        "title": "UART RX (uart_rx.pasm), 8 cycles/bit, 8N1 back to back",
        "ui": 8.0,
        "boxes": [(0.02, 0.0, "±2 % (typical UART budget)"), (0.03, 0.0, "±3 %")],
        "proved": (8 / (17 / 2) - 1, 8 / (23 / 3) - 1),
    },
    "man_rx": {
        "title": "Manchester RX (manchester_rx.pasm), 16 cycles/bit, frames as manchester_tx sends them",
        "ui": 16.0,
        "boxes": [(1e-4, 0.135 * 16, "802.3 10BASE-T scaled: ±0.01 %, ±0.135 UI")],
    },
    "eth_rx": {
        "title": "Ethernet RX (eth_10baset_rx_bridge.pasm), Manchester 50 cycles/bit, 6-byte frame + CRC-32",
        "ui": 50.0,
        "boxes": [(1e-4, 0.135 * 50, "802.3 14.3.1.3.1 scaled: ±0.01 %, ±13.5 ns per 100 ns bit")],
    },
    "usb_rx": {
        "title": "USB low-speed RX (usb_ls_rx.pasm), host to device, 33.33 cycles/bit nominal",
        "ui": 50e6 / 1.5e6,
        "boxes": [(0.015, 3.8, "USB 2.0 LS: ±1.5 %, tUJR1 ±152 ns between transitions = ±3.8 cycles per edge")],
    },
}

SURFACE = "#ffffff"
TEXT = "#191919"
TEXT2 = "#666666"
PASS = "#eeeeee"
SEQ = ["#cce3fd", "#9dc8f7", "#6aabf1", "#338ced", "#2370cd", "#1757ac", "#0e3d7e"]  # light -> dark


def fer_color(fer: float) -> str:
    if fer <= 0:
        return PASS
    # log bins: (0, 0.1 %], (0.1, 1], (1, 5], (5, 20], (20, 50], (50, 90], (90, 100]
    edges = [0.001, 0.01, 0.05, 0.2, 0.5, 0.9, 1.01]
    for e, c in zip(edges, SEQ):
        if fer <= e:
            return c
    return SEQ[-1]


FER_LABELS = ["≤0.1 %", "≤1 %", "≤5 %", "≤20 %", "≤50 %", "≤90 %", ">90 %"]


def load(d: Path) -> Dict[str, dict]:
    out = {}
    for rx in SPEC:
        f = d / f"{rx}.json"
        if f.exists():
            out[rx] = json.loads(f.read_text())
    return out


def grid(points: List[dict]) -> Tuple[List[float], List[float], Dict[Tuple[float, float], dict]]:
    g = {}
    for p in points:
        if p["series"] != "grid":
            continue
        g[(round(p["freq_err"] * 100, 4), p["jitter_uniform"])] = p
    fs = sorted({k[0] for k in g})
    js = sorted({k[1] for k in g})
    return fs, js, g


def zero_interval(fs: List[float], row: Dict[float, dict]) -> Optional[Tuple[float, float]]:
    """The run of zero-error grid points containing the one nearest 0 % (or the longest run)."""
    runs: List[List[float]] = []
    cur: List[float] = []
    for f in fs:
        p = row.get(f)
        if p is not None and p["frame_errors"] == 0:
            cur.append(f)
        else:
            if cur:
                runs.append(cur)
            cur = []
    if cur:
        runs.append(cur)
    if not runs:
        return None
    best = max(runs, key=lambda r: (any(abs(x) < 1e-9 for x in r), len(r)))
    return best[0], best[-1]


def svg(rx: str, data: dict) -> str:
    spec = SPEC[rx]
    fs, js, g = grid(data["points"])
    W, H = 760, 420
    ml, mr, mt, mb = 70, 230, 48, 56
    pw, ph = W - ml - mr, H - mt - mb
    df = fs[1] - fs[0] if len(fs) > 1 else 1.0
    f_lo, f_hi = fs[0] - df / 2, fs[-1] + df / 2
    # Jitter rows are not evenly spaced: draw them as equal-height bands.
    nj = len(js)

    def x(f: float) -> float:
        return ml + (f - f_lo) / (f_hi - f_lo) * pw

    def yb(i: float) -> float:  # band index (0 = bottom) -> y
        return mt + ph - i / nj * ph

    def yj(j: float) -> float:  # jitter value -> y, piecewise linear between band centres
        if j <= js[0]:
            return yb(0.5) + (yb(0) - yb(0.5)) * 0
        for i in range(nj - 1):
            if js[i] <= j <= js[i + 1]:
                t = (j - js[i]) / (js[i + 1] - js[i])
                return yb(i + 0.5 + t)
        return yb(nj - 0.5)

    o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" '
         f'font-family="system-ui, -apple-system, Segoe UI, sans-serif" font-size="12">',
         f'<rect width="{W}" height="{H}" fill="{SURFACE}"/>',
         f'<text x="{ml}" y="20" font-size="14" font-weight="600" fill="{TEXT}">{spec["title"]}</text>',
         f'<text x="{ml}" y="37" fill="{TEXT2}">Frame error rate per grid point; Lean lockstep on every cycle. '
         f'Gray = 0 errors.</text>']
    for i, j in enumerate(js):
        for f in fs:
            p = g.get((f, j))
            if p is None:
                continue
            fer = p["frame_errors"] / max(p["n"], 1)
            x0, x1 = x(f - df / 2), x(f + df / 2)
            o.append(f'<rect x="{x0 + 1:.1f}" y="{yb(i + 1) + 1:.1f}" width="{x1 - x0 - 2:.1f}" '
                     f'height="{yb(i) - yb(i + 1) - 2:.1f}" rx="2" fill="{fer_color(fer)}">'
                     f'<title>f = {f:+.2f} %, jitter ±{j:g} cycles: {p["frame_errors"]}/{p["n"]} frames bad, '
                     f'{p["bit_errors"]} bit errors</title></rect>')
    # Zero-error boundary: outline of the zero-error interval of each row.
    left, right = [], []
    for i, j in enumerate(js):
        iv = zero_interval(fs, {f: g[(f, j)] for f in fs if (f, j) in g})
        if iv is None:
            break
        left.append((x(iv[0] - df / 2), yb(i), yb(i + 1)))
        right.append((x(iv[1] + df / 2), yb(i), yb(i + 1)))
    if left:
        pts = []
        for xl, y0, y1 in left:
            pts += [(xl, y0), (xl, y1)]
        for xr, y0, y1 in reversed(right):
            pts += [(xr, y1), (xr, y0)]
        o.append('<polygon points="' + " ".join(f"{a:.1f},{b:.1f}" for a, b in pts) +
                 f'" fill="none" stroke="{TEXT}" stroke-width="2" stroke-linejoin="round"/>')
    # Spec boxes (dashed).
    for k, (fe, jit, label) in enumerate(spec["boxes"]):
        xa, xb = x(-fe * 100), x(fe * 100)
        ytop = yj(jit) if jit > 0 else yb(0.5)
        ya = yb(0)
        o.append(f'<rect x="{xa:.1f}" y="{ytop - (4 if jit == 0 else 0):.1f}" width="{max(xb - xa, 2):.1f}" '
                 f'height="{ya - ytop + (4 if jit == 0 else 0):.1f}" fill="none" stroke="#c2410c" '
                 f'stroke-width="2" stroke-dasharray="{"6 3" if k == 0 else "2 3"}"/>')
    if "proved" in spec:
        a, b = spec["proved"]
        yy = yb(0.5)
        o.append(f'<line x1="{x(a * 100):.1f}" y1="{yy:.1f}" x2="{x(b * 100):.1f}" y2="{yy:.1f}" '
                 f'stroke="{TEXT}" stroke-width="3"/>')
        for v in (a, b):
            o.append(f'<line x1="{x(v * 100):.1f}" y1="{yy - 7:.1f}" x2="{x(v * 100):.1f}" y2="{yy + 7:.1f}" '
                     f'stroke="{TEXT}" stroke-width="3"/>')
    # Axes.
    o.append(f'<line x1="{ml}" y1="{mt + ph}" x2="{ml + pw}" y2="{mt + ph}" stroke="{TEXT2}"/>')
    step = 1 if (fs[-1] - fs[0]) <= 4 else 2
    if fs[-1] - fs[0] <= 2.5:
        step = 0.2
    t = math.ceil(fs[0] / step) * step
    while t <= fs[-1] + 1e-9:
        o.append(f'<line x1="{x(t):.1f}" y1="{mt + ph}" x2="{x(t):.1f}" y2="{mt + ph + 4}" stroke="{TEXT2}"/>')
        lab = "0" if abs(t) < 1e-9 else f"{t:+.{1 if step < 1 else 0}f}"
        o.append(f'<text x="{x(t):.1f}" y="{mt + ph + 17}" text-anchor="middle" fill="{TEXT2}">{lab}</text>')
        t += step
    o.append(f'<text x="{ml + pw / 2}" y="{H - 14}" text-anchor="middle" fill="{TEXT}">frequency error of the '
             f'transmitter, % (+ = fast)</text>')
    for i, j in enumerate(js):
        o.append(f'<text x="{ml - 6}" y="{yb(i + 0.5) + 4:.1f}" text-anchor="end" fill="{TEXT2}">±{j:g}</text>')
    o.append(f'<text transform="translate(16 {mt + ph / 2}) rotate(-90)" text-anchor="middle" fill="{TEXT}">'
             f'peak uniform jitter per edge, cycles (UI = {spec["ui"]:.4g})</text>')
    # Legend.
    lx, ly = ml + pw + 18, mt + 4
    o.append(f'<text x="{lx}" y="{ly}" font-weight="600" fill="{TEXT}">Frame error rate</text>')
    rows = [(PASS, "0 errors")] + list(zip(SEQ, FER_LABELS))
    for k, (c, lab) in enumerate(rows):
        yy = ly + 10 + k * 18
        o.append(f'<rect x="{lx}" y="{yy}" width="14" height="12" rx="2" fill="{c}"/>')
        o.append(f'<text x="{lx + 20}" y="{yy + 10}" fill="{TEXT}">{lab}</text>')
    yy = ly + 10 + len(rows) * 18 + 8
    o.append(f'<line x1="{lx}" y1="{yy + 6}" x2="{lx + 14}" y2="{yy + 6}" stroke="{TEXT}" stroke-width="2"/>')
    o.append(f'<text x="{lx + 20}" y="{yy + 10}" fill="{TEXT}">0-error boundary</text>')
    for k, (fe, jit, label) in enumerate(spec["boxes"]):
        yy += 20
        o.append(f'<line x1="{lx}" y1="{yy + 6}" x2="{lx + 14}" y2="{yy + 6}" stroke="#c2410c" stroke-width="2" '
                 f'stroke-dasharray="{"6 3" if k == 0 else "2 3"}"/>')
        words = label.split(" ")
        lines, cur = [], ""
        for w in words:
            if len(cur) + len(w) > 26:
                lines.append(cur)
                cur = w
            else:
                cur = f"{cur} {w}".strip()
        lines.append(cur)
        for n, ln in enumerate(lines):
            o.append(f'<text x="{lx + 20}" y="{yy + 10 + 14 * n}" fill="{TEXT}">{ln}</text>')
        yy += 14 * (len(lines) - 1)
    if "proved" in spec:
        yy += 20
        o.append(f'<line x1="{lx}" y1="{yy + 6}" x2="{lx + 14}" y2="{yy + 6}" stroke="{TEXT}" stroke-width="3"/>')
        o.append(f'<text x="{lx + 20}" y="{yy + 10}" fill="{TEXT}">proved range (Lean checker),</text>')
        o.append(f'<text x="{lx + 20}" y="{yy + 24}" fill="{TEXT}">P in [23/3, 17/2], no jitter</text>')
    o.append("</svg>")
    return "\n".join(o)


def fmt_pt(p: dict) -> str:
    return f'{p["frame_errors"]}/{p["n"]}'


def tables(rx: str, data: dict) -> str:
    spec = SPEC[rx]
    pts = data["points"]
    fs, js, g = grid(pts)
    m = data["meta"]
    o = [f"### {spec['title']}", "",
         f"![{rx}]({rx}.svg)", "",
         f"Seed {m['seed']}, {sum(p['n'] for p in pts)} frames, {m['lockstep_cycles']:,} cycles in Lean lockstep, "
         f"{m['seconds'] / 60:.0f} min"
         + (f" (series {', '.join(m['merged_series'])} run separately, {m['merged']['lockstep_cycles']:,} cycles)" if m.get("merged_series") else "")
         + ".", "",
         "| peak jitter (cycles) | peak jitter (UI) | zero-error frequency range (grid) | frames per point | frame errors at the next grid point below / above |",
         "| --: | --: | :-: | :-: | :-: |"]
    for j in js:
        row = {f: g[(f, j)] for f in fs if (f, j) in g}
        iv = zero_interval(fs, row)
        ns = sorted({p["n"] for p in row.values()})
        if iv is None:
            o.append(f"| ±{j:g} | ±{j / spec['ui']:.3f} | none | {'/'.join(map(str, ns))} | |")
            continue
        lo = row.get(round(iv[0] - (fs[1] - fs[0]), 4))
        hi = row.get(round(iv[1] + (fs[1] - fs[0]), 4))
        edge = f"{fmt_pt(lo) if lo else '-'} / {fmt_pt(hi) if hi else '-'}"
        o.append(f"| ±{j:g} | ±{j / spec['ui']:.3f} | {iv[0]:+.2f} % .. {iv[1]:+.2f} % | {'/'.join(map(str, ns))} | {edge} |")
    o.append("")
    key = [p for p in pts if p["key"] or p["series"] in ("proved", "spec")]
    if key:
        o += ["Points run with the full frame count:", "",
              "| series | freq error | jitter (cycles) | frames | frame errors | lost | wrong | bit errors / bits |",
              "| --- | --: | --: | --: | --: | --: | --: | --: |"]
        for p in key:
            o.append(f"| {p['series']} | {p['freq_err'] * 100:+.3f} % | ±{p['jitter_uniform']:g} | {p['n']} | "
                     f"{p['frame_errors']} | {p['lost']} | {p['bad']} | {p['bit_errors']} / {p['bits']} |")
        o.append("")
    other = [p for p in pts if p["series"] in ("gauss", "dcd", "glitch", "gap")]
    if other:
        o += ["Other impairments:", "",
              "| series | freq error | parameter | frames | frame errors | bit errors / bits |",
              "| --- | --: | --- | --: | --: | --: |"]
        for p in other:
            s = p["series"]
            gap = "" if p["gap_ui"] is None else f"gap {p['gap_ui']:g} UI"
            par = {"gauss": f"σ = {p['jitter_gauss']:g} cycles",
                   "dcd": f"DCD {p['dcd']:g} cycles",
                   "glitch": f"{p['glitch_rate'] * 1000:g} glitches / 1000 cycles, {p['glitch_width']:g} cycles wide "
                             f"({p['glitches']} injected)",
                   "gap": gap}[s]
            o.append(f"| {s} | {p['freq_err'] * 100:+.2f} % | {par} | {p['n']} | {p['frame_errors']} | "
                     f"{p['bit_errors']} / {p['bits']} |")
        o.append("")
    return "\n".join(o)


def main() -> None:
    src = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build" / "jitter"
    dst = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "docs" / "jitter"
    dst.mkdir(parents=True, exist_ok=True)
    data = load(src)
    if not data:
        raise SystemExit(f"no sweep results in {src}; run `make jitter-sweep`")
    md = ["# Jitter sweep results (generated by `scripts/jitter_report.py`)", "",
          "Method and discussion: [`../JITTER.md`](../JITTER.md).", ""]
    for rx, d in data.items():
        (dst / f"{rx}.svg").write_text(svg(rx, d))
        md.append(tables(rx, d))
        print(f"{rx}: {dst / (rx + '.svg')}")
    (dst / "results.md").write_text("\n".join(md))
    print(f"tables: {dst / 'results.md'}")


if __name__ == "__main__":
    main()
