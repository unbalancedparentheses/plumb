#!/usr/bin/env python3
"""Judge's outside-decoder step for the lpc blind trial (not part of the firmware or checker).

  python3 -I docs/blind-trial/lpc/judge_sigrok_lpc.py <capture dir>

1. Decodes the checker's pin captures (PLUMB_CAPTURE_DIR) with sigrok's `lpc` decoder, the
   way scripts/sigrok_check.py does: only stretches with ui_in[7] = 0, one sample per chip
   cycle, downsample=20. Channels are the resolved pad levels in the capture (uio<k>: chip
   output where uio_oe = 1, else the level the checker's target / pull resistors put on the
   pad), so the tri-state LAD lines with pull-ups and the pulled-down LCLK are already the
   wire view. LAD0-3 = uio0-3, LCLK = uio4, LFRAME# = uio5, LRESET# = uio6 (INTERFACE.md).
2. Reference control: the same decoder on a textbook LPC waveform (spec 1.1 field order, a
   free-running clock, LFRAME# low for the one START clock, LAD changing on the falling edge)
   carrying the first two directed cycles. Nothing from Plumb goes into it.
3. Negative control: one LAD bit inverted for one LPC clock (from the falling edge before a
   host-driven rising edge to the falling edge after it), in the segment of the first cycle.
"""
from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
from sigrok_check import read_capture, run_segments, write_vcd  # noqa: E402

DEC = "lpc:lframe=p.lframe:lclk=p.lclk:lad0=p.lad0:lad1=p.lad1:lad2=p.lad2:lad3=p.lad3:lreset=p.lreset"
PADS = {"lad0": "uio0", "lad1": "uio1", "lad2": "uio2", "lad3": "uio3",
        "lclk": "uio4", "lframe": "uio5", "lreset": "uio6"}


def sr() -> List[str]:
    return ["sigrok-cli"] if shutil.which("sigrok-cli") else ["nix", "shell", "nixpkgs#sigrok-cli", "-c", "sigrok-cli"]


def decode(chans: Dict[str, List[int]], downsample: int = 20) -> List[str]:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "seg.vcd"
        write_vcd(p, chans)
        res = subprocess.run(sr() + ["-I", f"vcd:downsample={downsample}", "-i", str(p), "-P", DEC],
                             capture_output=True, text=True)
        out = [l for l in res.stdout.splitlines() if l.strip()]
        err = [l for l in res.stderr.splitlines() if "srd:" in l or "Error" in l]
        return out + [f"STDERR {l}" for l in err]


def seg_chans(seg) -> Dict[str, List[int]]:
    return {nm: [r[pad] for r in seg] for nm, pad in PADS.items()}


def rises(ch: Dict[str, List[int]]) -> List[int]:
    c = ch["lclk"]
    return [t for t in range(1, len(c)) if c[t] and not c[t - 1]]


def textbook(cycles) -> List[Dict[str, List[int]]]:
    """One waveform per cycle: (lframe, lad) per LPC clock, 2 samples low then 2 high."""
    out = []
    for clocks in cycles:
        clocks = [(1, 15)] + clocks
        ch = {k: [] for k in PADS}
        for fr, lad in clocks:
            for hi in (0, 0, 1, 1):
                ch["lframe"].append(fr)
                ch["lclk"].append(hi)
                ch["lreset"].append(1)
                for b in range(4):
                    ch[f"lad{b}"].append((lad >> b) & 1)
        out.append(ch)
    return out


def io_write(addr, data):
    n = [0, 0b0010] + [(addr >> s) & 15 for s in (12, 8, 4, 0)] + [data & 15, data >> 4, 15, 15, 0, 15, 15]
    return [(0 if i == 0 else 1, v) for i, v in enumerate(n)]


def io_read(addr, data):
    n = [0, 0b0000] + [(addr >> s) & 15 for s in (12, 8, 4, 0)] + [15, 15, 0, data & 15, data >> 4, 15, 15]
    return [(0 if i == 0 else 1, v) for i, v in enumerate(n)]


def main() -> int:
    cap = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build" / "captures"
    print("## Reference control: textbook waveforms, W io 0x0080 <- 0xA5, then R io 0x0080 -> 0xA5")
    ref = [decode(ch, 1) for ch in textbook([io_write(0x0080, 0xA5), io_read(0x0080, 0xA5)])]
    for k, lines in enumerate(ref):
        print(f"### textbook cycle {k}")
        print("\n".join(lines))

    for vcd in sorted(cap.glob("test_lpc_*.vcd")):
        segs = [s for s in run_segments(read_capture(vcd)) if rises(seg_chans(s))]
        print(f"\n## {vcd.name}: {len(segs)} run segments with LCLK edges")
        decoded = []
        for k, s in enumerate(segs):
            ch = seg_chans(s)
            lines = decode(ch)
            decoded.append(lines)
            nibbles = " ".join(f"{'S' if not ch['lframe'][t] else ''}"
                               f"{sum(ch[f'lad{b}'][t] << b for b in range(4)):X}" for t in rises(ch))
            print(f"### segment {k}: {len(rises(ch))} LCLK rises; (LFRAME# low = S) LAD per rise: {nibbles}")
            print("\n".join(lines) if lines else "(no annotation)")
        if vcd.name == "test_lpc_directed.vcd" and len(decoded) >= 2:
            same = decoded[0] == ref[0] and decoded[1] == ref[1]
            print(f"\n## Directed cycles 0 and 1 decoded exactly like the textbook waveforms: {same}")
            # Negative control: invert LAD1 for the clock of the 3rd host-driven address nibble.
            ch = seg_chans(segs[0])
            r = rises(ch)
            t = r[4]  # START, CYCTYPE, ADDR0, ADDR1, ADDR2 -> the 5th rise
            c = ch["lclk"]
            a = max(i for i in range(t) if c[i - 1] and not c[i]) if any(
                c[i - 1] and not c[i] for i in range(1, t)) else 0
            b = min((i for i in range(t + 1, len(c)) if c[i - 1] and not c[i]), default=len(c))
            for i in range(a, b):
                ch["lad1"][i] ^= 1
            bad = decode(ch)
            print(f"\n## Negative control: LAD1 inverted on samples {a}..{b - 1} of segment 0 "
                  f"(the clock rising at sample {t}, ADDR nibble 3 of 4)")
            print("\n".join(bad))
            print(f"decoded differently: {bad != decoded[0]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
