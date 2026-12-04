#!/usr/bin/env python3
"""Judge's outside-decoder step for the ir_irmp blind trial (not part of the firmware or checker).

  python3 -I docs/blind-trial/ir_irmp/judge_sigrok_ir_irmp.py <capture dir> [seed] [quick]

1. Reads the checker's pin captures (PLUMB_CAPTURE_DIR, test_blind_ir_irmp_<proto>.vcd) as a
   stream of changes (the captures are 12 to 16 million cycles each, too long for
   scripts/sigrok_check.py's one-dict-per-cycle reader), keeps only the stretches with
   ui_in[7] = 0, as scripts/sigrok_check.py does, and writes the demodulated pin uo_out[4] of each
   stretch, unaltered, to a one-channel VCD (1 ns timescale, one chip cycle = 20 ns).
2. Decodes it with `sigrok-cli -I vcd:downsample=20 -P ir_irmp` (50 MHz samplerate, a multiple of
   the IRMP library's 20 kHz; polarity active-low, the decoder default: low = mark).
3. Compares the decoded frames with the frames the checker's test sends for this seed (the plan
   is rebuilt here with the same random draws as test_blind_ir_irmp_checker.py) under IRMP's own
   field conventions (irmp/irmp.c, irmpprotocols.h at the pinned commit).
4. Negative control per protocol: one bit of the first frame corrupted on the pin (pulse distance:
   that bit's space 1 <-> 3 units; pulse width: that bit's mark 1 <-> 2 units; RC-5: the pin level
   inverted for that bit's whole bit time, which flips the Manchester bit and keeps the timing).
5. Everything runs twice: on the capture as recorded, and with the trailing idle (pin high, after
   the last frame) extended by 5 ms. IRMP reports a frame that ends in a stop mark (NEC,
   Samsung32) only after 15.5 ms of darkness (IRMP_TIMEOUT_TIME); the checker's test stops the
   trace 15.0 to 15.5 ms after the last edge. See RESULT.md.

Environment: IRMP_LIB_DIR = directory with libirmp.so (put on LD_LIBRARY_PATH).
"""
from __future__ import annotations

import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import List, Optional, Tuple

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "docs" / "blind-trial" / "checkers" / "ir_irmp"))
import ir_model as M  # noqa: E402  (only the Frame constructors and frame_bits)

CYCLE_NS = 20
# The decoder loads libirmp.so with a bare dlopen("libirmp.so"); nixpkgs ships the library in
# libsigrokdecode's lib/ but sigrok-cli does not find it there. IRMP_LIB_DIR names the directory
# to put on LD_LIBRARY_PATH (nixpkgs' copy, or one built from the pinned libsigrokdecode source).
ENV = dict(os.environ)
if os.environ.get("IRMP_LIB_DIR"):
    ENV["LD_LIBRARY_PATH"] = os.environ["IRMP_LIB_DIR"] + ":" + os.environ.get("LD_LIBRARY_PATH", "")
Runs = List[Tuple[int, int]]          # (level, length in cycles)


def sr() -> List[str]:
    return ["sigrok-cli"] if shutil.which("sigrok-cli") else ["nix", "shell", "nixpkgs#sigrok-cli", "-c", "sigrok-cli"]


# ------------------------------------------------------------------------------------------------
# Capture: stream the VCD, keep (cycle, ui7, uo4) changes.
# ------------------------------------------------------------------------------------------------
def read_segments(path: Path) -> List[Runs]:
    """Runs of uo4 within each ui7 = 0 stretch, unaltered."""
    ids = {}
    ui7, uo4 = 0, 0
    segs: List[Runs] = []
    seg: Optional[Runs] = None
    run_lvl, run_start = 0, 0
    t = 0
    pend = {}

    def apply(at: int) -> None:
        nonlocal ui7, uo4, seg, run_lvl, run_start
        n7 = pend.get("ui7", ui7)
        n4 = pend.get("uo4", uo4)
        if seg is not None and n7 == 1:                     # stretch ends
            if at > run_start:
                seg.append((run_lvl, at - run_start))
            if sum(n for _, n in seg) >= 16:
                segs.append(seg)
            seg = None
        elif seg is not None and n4 != run_lvl:            # edge inside the stretch
            if at > run_start:
                seg.append((run_lvl, at - run_start))
            run_lvl, run_start = n4, at
        if seg is None and n7 == 0 and (ui7 == 1 or at == 0):
            seg, run_lvl, run_start = [], n4, at
        ui7, uo4 = n7, n4

    with path.open() as f:
        for line in f:
            if line.startswith("$var"):
                m = re.match(r"\$var wire 1 (\S+) (\S+) \$end", line)
                if m and m.group(2) in ("ui7", "uo4"):
                    ids[m.group(1)] = m.group(2)
            elif line.startswith("#"):
                nt = int(line[1:]) // CYCLE_NS
                if pend or nt == 0:
                    apply(t)
                pend = {}
                t = nt
            elif line[:1] in "01":
                k = line[1:].strip()
                if k in ids:
                    pend[ids[k]] = int(line[0])
    if pend:
        apply(t)
    if seg is not None:                                    # trace ends inside a stretch
        if t > run_start:
            seg.append((run_lvl, t - run_start))
        if sum(n for _, n in seg) >= 16:
            segs.append(seg)
    return segs


def write_vcd(path: Path, runs: Runs) -> None:
    with path.open("w") as f:
        f.write("$timescale 1 ns $end\n$scope module p $end\n$var wire 1 ! ir $end\n"
                "$upscope $end\n$enddefinitions $end\n")
        t = 0
        for lvl, n in runs:
            f.write(f"#{t * CYCLE_NS}\n{lvl}!\n")
            t += n
        f.write(f"#{t * CYCLE_NS}\n")


def decode(runs: Runs) -> List[str]:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "ir.vcd"
        write_vcd(p, runs)
        res = subprocess.run(sr() + ["-I", "vcd:downsample=20", "-i", str(p), "-P", "ir_irmp:ir=p.ir"],
                             capture_output=True, text=True, env=ENV)
        out = [l for l in res.stdout.splitlines() if l.strip()]
        err = [l for l in res.stderr.splitlines() if l.strip()]
        return out + [f"STDERR {l}" for l in err]


ANN = re.compile(r"Protocol: (\S+) \((\d+)\), Address 0x([0-9a-f]+), Command: 0x([0-9a-f]+), Flags: (.*)$")


def parse(lines: List[str]) -> List[Tuple[str, int, int, str]]:
    out = []
    for l in lines:
        m = ANN.search(l)
        if m:
            out.append((m.group(1), int(m.group(3), 16), int(m.group(4), 16), m.group(5).strip()))
    return out


# ------------------------------------------------------------------------------------------------
# Expected frames: the checker's plans (same random draws), mapped to IRMP's conventions.
# ------------------------------------------------------------------------------------------------
def plans(seed: int, quick: bool):
    rng = random.Random(seed * 10 + 1)
    a, c = rng.randrange(256), rng.randrange(256)
    a16, c2 = rng.randrange(1 << 16), rng.randrange(256)
    if (a16 & 0xFF) ^ (a16 >> 8) == 0xFF:
        a16 ^= 0x0100
    nec = [M.nec(a, a ^ 0xFF, c, c ^ 0xFF), M.nec_repeat(), M.nec_repeat(),
           M.nec(a16 & 0xFF, a16 >> 8, c2, c2 ^ 0xFF)]
    rng = random.Random(seed * 10 + 2)
    c1, d1, c2_, d2 = (rng.randrange(256) for _ in range(4))
    f1 = M.samsung32(c1, c1, d1, d1 ^ 0xFF)
    sam = [f1, f1, M.samsung32(c2_, c2_, d2, d2 ^ 0xFF)]
    rng = random.Random(seed * 10 + 3)
    f12 = M.sirc(12, rng.randrange(128), rng.randrange(32))
    f15 = M.sirc(15, rng.randrange(128), rng.randrange(256))
    f20 = M.sirc(20, rng.randrange(128), rng.randrange(32), rng.randrange(256))
    sirc = [f12, f12, f15, f20]
    rng = random.Random(seed * 10 + 4)
    t = rng.randrange(2)
    r1 = M.rc5(t, rng.randrange(32), rng.randrange(64))
    r2 = M.rc5(1 - t, rng.randrange(32), 64 + rng.randrange(64))
    rc5 = [r1, r1, r2]
    p = {"nec": nec, "samsung32": sam, "sirc": sirc, "rc5": rc5}
    if quick:
        p = {k: (v[:2] if k == "nec" else v[:1]) for k, v in p.items()}
    return p


def irmp_expect(frames) -> List[Tuple[str, int, int, str]]:
    """IRMP conventions (irmp.c, irmpprotocols.h at the pinned commit):
    NEC: address = byte0 | byte1 << 8, command = byte2 (after checking byte3 = ~byte2); the NEC
      repeat code is reported with the last NEC address/command and flag 'repeat'.
    SAMSG32: address = byte0 | byte1 << 8, command = byte2 | byte3 << 8; the same frame again
      within 150 ms is reported with flag 'repeat'.
    SIRCS: command = the first 15 wire bits (LSB first), address = wire bits 15..19, with the
      number of bits beyond 12 in the high byte (irmp.c, irmp_tmp_address |= ... << 8); the same
      frame again within 80 ms (AUTO_FRAME_REPETITION_TIME) is IRMP's SIRCS auto-repetition and
      is skipped, not reported ("code skipped: SIRCS auto repetition frame").
    RC5: address = 5 bits (toggle cleared), command = 6 bits | 0x40 when S2 = 0 (RC-5X); the same
      frame (same toggle) again is reported with flag 'repeat'."""
    out, last = [], None
    for f in frames:
        if f.proto == "NEC":
            last = ("NEC", f.get("b0") | f.get("b1") << 8, f.get("b2"))
            out.append(last + ("-",))
        elif f.proto == "NEC_REPEAT":
            out.append(last + ("repeat",))
        elif f.proto == "SAMSUNG32":
            e = ("SAMSG32", f.get("b0") | f.get("b1") << 8, f.get("b2") | f.get("b3") << 8)
            out.append(e + ("repeat" if e == last else "-",))
            last = e
        elif f.proto.startswith("SIRC"):
            n = int(f.proto[4:])
            v = sum(b << i for i, b in enumerate(M.frame_bits(f)))
            e = ("SIRCS", (n - 12) << 8 | ((v >> 15) & 0x1F), v & 0x7FFF)
            if e != last:
                out.append(e + ("-",))
            last = e
        elif f.proto == "RC5":
            e = ("RC5", f.get("addr"), f.get("cmd"), f.get("toggle"))
            out.append(e[:3] + ("repeat" if e == last else "-",))
            last = e
    return out


def pad(runs: Runs, ms: float) -> Runs:
    """Extend the trailing idle (space, pin high) by `ms` milliseconds; nothing else changes."""
    if not ms or not runs or runs[-1][0] != 1:
        return runs
    return runs[:-1] + [(1, runs[-1][1] + int(ms * 50_000))]


# ------------------------------------------------------------------------------------------------
# Negative control: corrupt one bit of the first frame.
# ------------------------------------------------------------------------------------------------
def first_frame(runs: Runs, unit: int) -> int:
    """Index of the first mark run that starts after at least 5 units of space."""
    for i, (lvl, n) in enumerate(runs):
        if lvl == 0 and i > 0 and runs[i - 1][0] == 1 and runs[i - 1][1] >= 5 * unit:
            return i
    raise ValueError("no frame")


def corrupt(label: str, runs: Runs, bit: int) -> Tuple[Runs, str]:
    r = list(runs)
    if label in ("nec", "samsung32"):
        i = first_frame(r, 28130)
        j = i + 3 + 2 * bit                   # leader M, leader S, then (M, S) per bit: the bit's space
        u = r[i + 2][1]                       # one unit = the first bit's mark
        lvl, n = r[j]
        new = u if n > 2 * u else 3 * u
        r[j] = (lvl, new)
        r[-1] = (r[-1][0], r[-1][1] - (new - n))   # keep the total length
        return r, f"run {j}: space of bit {bit} {n} -> {new} cycles"
    if label == "sirc":
        i = first_frame(r, 30011)
        j = i + 2 + 2 * bit                   # leader M, then (S, M) per bit: the bit's mark
        u = r[i + 1][1]
        lvl, n = r[j]
        new = u if n > 1.5 * u else 2 * u
        r[j] = (lvl, new)
        r[-1] = (r[-1][0], r[-1][1] - (new - n))
        return r, f"run {j}: mark of bit {bit} {n} -> {new} cycles"
    if label == "rc5":
        half = 44459
        i = first_frame(r, half)
        t0 = sum(n for _, n in r[:i]) - half  # start of S1 (its first half is a space)
        a, b = t0 + 2 * half * bit, t0 + 2 * half * (bit + 1)
        # expand to per-cycle levels only over the window
        out, t = [], 0
        for lvl, n in r:
            s, e = t, t + n
            for lo, hi, inv in ((s, min(e, a), 0), (max(s, a), min(e, b), 1), (max(s, b), e, 0)):
                if hi > lo:
                    out.append((lvl ^ inv, hi - lo))
            t = e
        merged: Runs = []
        for lvl, n in out:
            if merged and merged[-1][0] == lvl:
                merged[-1] = (lvl, merged[-1][1] + n)
            else:
                merged.append((lvl, n))
        return merged, f"pin inverted on cycles {a}..{b - 1} of the stretch (bit {bit}, one bit time)"
    raise ValueError(label)


NEG_BIT = {"nec": 16, "samsung32": 16, "sirc": 3, "rc5": 10}   # a command bit in each


def run(cap: Path, exp, pad_ms: float) -> bool:
    print(f"\n# Trailing idle extended by {pad_ms} ms" if pad_ms else "\n# Capture as recorded (no padding)")
    allok = True
    for label in ("nec", "samsung32", "sirc", "rc5"):
        vcd = cap / f"test_blind_ir_irmp_{label}.vcd"
        if not vcd.exists():
            print(f"## {label}: no capture")
            allok = False
            continue
        segs = read_segments(vcd)
        big = [s for s in segs if sum(n for _, n in s) >= 50_000]        # >= 1 ms
        print(f"## {vcd.name}: {len(segs)} stretches with ui7 = 0, {len(big)} longer than 1 ms "
              f"({[sum(n for _, n in s) for s in big]} cycles); trailing idle as recorded "
              f"{[round(s[-1][1] / 50_000, 3) for s in big]} ms")
        got_lines: List[str] = []
        for s in big:
            got_lines += decode(pad(s, pad_ms))
        print("\n".join(l for l in got_lines if "STDERR sr: input/vcd" not in l) or "(no annotation)")
        got = parse(got_lines)
        want = irmp_expect(exp[label])
        print(f"expected (IRMP fields): {[(p, hex(a), hex(c), fl) for p, a, c, fl in want]}")
        ok = got == want
        print(f"{label}: decoded frames equal the expected frames: {ok}")
        allok &= ok
        # Negative control on the stretch with the first frame.
        s = pad(big[0], pad_ms)
        bad, how = corrupt(label, s, NEG_BIT[label])
        bl = decode(bad)
        print(f"### negative control ({how})")
        print("\n".join(l for l in bl if "STDERR sr: input/vcd" not in l) or "(no annotation)")
        ref = decode(s)
        diff = parse(bl) != parse(ref)
        print(f"{label}: negative control decoded differently or rejected: {diff}")
        allok &= diff
    print(f"## {'PASS' if allok else 'FAIL'} (trailing idle +{pad_ms} ms)")
    return allok


def main() -> int:
    cap = Path(sys.argv[1])
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 2026
    quick = len(sys.argv) > 3 and sys.argv[3] not in ("0", "")
    exp = plans(seed, quick)
    raw = run(cap, exp, 0)
    padded = run(cap, exp, 5.0)
    print(f"\n## ALL: as recorded {'PASS' if raw else 'FAIL'}; trailing idle +5 ms {'PASS' if padded else 'FAIL'}")
    return 0 if padded else 1


if __name__ == "__main__":
    sys.exit(main())
