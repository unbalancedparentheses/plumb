#!/usr/bin/env python3
"""Blind trial, PJDL (judge): decode the checker test's pin captures with sigrok's `pjdl` decoder.

Follows scripts/sigrok_check.py: only the stretches where the lanes run (ui7 = 0) are decoded,
the capture is fed at one sample per chip cycle (`vcd:downsample=20`, 50 MHz), and the bus is
taken as a pull-down line:

    bus = uio_oe[0] ? uio_out[0] : uio_in[0]

(uio_in[0] is what the checker's bench drives back onto the pad: the wired OR of the chip, the
far end and any other node, with the pull-down as the default 0).

The expected frames are rebuilt from the checker test's own seeds (same RNG calls as
docs/blind-trial/checkers/pjdl/test_blind_pjdl_checker.py), not taken from the far end.

Negative control: one data-bit cell (2200 cycles) of the first frame's byte that has the most
edges is inverted, as sigrok_check.py does; the decode must then differ from the expected
bytes.

Usage: python3 judge_sigrok.py <capture dir> [--long]
"""
from __future__ import annotations

import math
import random
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
from sigrok_check import read_capture, run_segments, write_vcd  # noqa: E402

SEED = 20261204
BIT = 2200
ACK, NAK = 0x06, 0x15


def windows_for(n: int) -> int:
    return min(255, 1 + math.ceil((1000 * n + 389) / 834))


def expected_frames(long: bool):
    """(test name, [(bytes, response or None)]) in wire order."""
    out = {}
    rng = random.Random(SEED)
    rb = lambda n: [rng.randrange(256) for _ in range(n)]  # noqa: E731
    n4 = rng.randint(4, 12)
    n6 = rng.randint(13, 24)
    f = []
    f.append((rb(1), ACK)); rng.randint(10, 200)
    f.append((rb(2), NAK)); rng.randint(10, 200)
    f.append(([0x00, 0xFF, rng.randrange(256)], ACK))
    d = rb(n4); r = rng.randrange(1, 256); rng.randint(1, max(1, windows_for(n4) - 2)); rng.randint(10, 200)
    f.append((d, r))
    f.append(([0xFF], None))
    d = rb(n6); rng.randint(10, 200)
    f.append((d, ACK))
    f.append((rb(rng.randint(3, 9)), None))
    f.append((rb(rng.randint(1, 6)), None))  # T = 0
    f.append((rb(2), ACK))
    out["test_blind_pjdl_frames"] = f

    rng = random.Random(SEED ^ 0x5A5A)
    t = 0
    while t < 80_000:
        t += rng.randint(2_000, 20_000)
        w = rng.randint(550, 5_000)
        t += w
    out["test_blind_pjdl_carrier_sense"] = [([rng.randrange(256) for _ in range(5)], ACK)]

    rng = random.Random(SEED ^ 0x1234)
    n = 255 if long else 40
    a = [rng.randrange(256) for _ in range(n)]
    b = [rng.randrange(256) for _ in range(n)]
    out["test_blind_pjdl_long_frame"] = [(a, ACK), (b, None)]
    return out


def bus(r) -> int:
    return r["uioout0"] if r["uiooe0"] else r["uioin0"]


def sigrok_cmd():
    if shutil.which("sigrok-cli"):
        return ["sigrok-cli"]
    return ["nix", "shell", "nixpkgs#sigrok-cli", "-c", "sigrok-cli"]


def decode(segs, corrupt_at=None):
    """Decode every ui7=0 segment; return the annotation lines. corrupt_at = (seg, cycle)."""
    lines = []
    with tempfile.TemporaryDirectory() as td:
        for k, seg in enumerate(segs):
            w = [bus(r) for r in seg]
            if corrupt_at and corrupt_at[0] == k:
                for t in range(corrupt_at[1], corrupt_at[1] + BIT):
                    w[t] ^= 1
            p = Path(td) / f"seg{k}.vcd"
            write_vcd(p, {"data": w})
            cmd = sigrok_cmd() + ["-I", "vcd:downsample=20", "-i", str(p), "-P",
                                  "pjdl:data=p.data:mode=1", "-A",
                                  "pjdl=frame_init:byte:frame_wait:sync_loss"]
            res = subprocess.run(cmd, capture_output=True, text=True)
            if res.returncode:
                raise RuntimeError(res.stderr)
            lines += [f"seg{k}: {l}" for l in res.stdout.splitlines() if l.strip()]
    return lines


def frames_of(lines, lengths):
    """Frames from the decoder's byte row: a FRAME INIT, then the data bytes, then (after an
    optional WAIT) the response byte. The decoder does not know the frame length (in PJON it is
    in the packet header), so the first N bytes after the INIT are the data and anything after
    them, up to the next INIT, is the response. Only the `frame_init`, `byte`, `frame_wait` and
    `sync_loss` classes are used: the `frame_bytes` summary is emitted only when the decoder
    flushes a frame (on the next FRAME INIT or a sync loss), so the last frame of a capture
    segment, cut by the host's readback, never gets one."""
    raw = []
    for l in lines:
        m = re.search(r"pjdl-1: (.*)$", l)
        if not m:
            continue
        a = m.group(1).strip()
        if a.startswith("FRAME INIT"):
            raw.append([[], ""])
        elif re.fullmatch(r"[0-9a-f]{2}", a) and raw:
            raw[-1][0].append(int(a, 16))
        elif a.startswith("WAIT") and raw:
            raw[-1][1] += " WAIT"
    fr = []
    for i, (b, w) in enumerate(raw):
        n = lengths[i] if i < len(lengths) else len(b)
        tail = (w + " " + " ".join("%02x" % x for x in b[n:])).strip()
        fr.append((b[:n], tail))
    return fr


def first_data_bit(segs, frame_no):
    """Segment and cycle of bit 0 of byte 0 of the given frame (counting frames in the capture,
    by the 3-pad initializer). Pads are high runs of >= 5000 cycles."""
    count = -1
    for k, seg in enumerate(segs):
        w = [bus(r) for r in seg]
        t, n = 0, len(w)
        pads = []
        while t < n:
            if w[t]:
                s = t
                while t < n and w[t]:
                    t += 1
                pads.append((s, t))
            else:
                t += 1
        i = 0
        while i + 3 < len(pads):
            # three initializer pads of ~5500, each followed by ~2200 low, then byte 0's pad
            if all(5000 <= e - s <= 6500 for s, e in pads[i:i + 4]) and \
               all(1900 <= pads[j + 1][0] - pads[j][1] <= 3100 for j in range(i, i + 3)):
                count += 1
                if count == frame_no:
                    fall = pads[i + 3][1]  # byte 0's pad falls; then the pad low bit (2200)
                    return k, fall + BIT  # bit 0 cell starts here
                i += 4
            else:
                i += 1
    return None


def main():
    cap = Path(sys.argv[1])
    long = "--long" in sys.argv
    exp = expected_frames(long)
    ok_all = True
    for test, frames in exp.items():
        f = cap / f"{test}.vcd"
        if not f.exists():
            print(f"{test}: no capture")
            ok_all = False
            continue
        rows = read_capture(f)
        segs = run_segments(rows)
        lines = decode(segs)
        got = frames_of(lines, [len(d) for d, _ in frames])
        warn = [l for l in lines if "length" in l]
        print(f"== {test}: {len(rows)} cycles, {len(segs)} ui7=0 segments, "
              f"{len(got)} frames decoded, {len(warn)} sync-loss warnings")
        for i, (b, tail) in enumerate(got):
            txt = " ".join("%02x" % x for x in b)
            print(f"   decoded frame {i}: INIT {txt[:150]}{' ...' if len(txt) > 150 else ''} | after: '{tail}'")
        for l in warn:
            print("   warn " + l)
        ok = len(got) == len(frames)
        for i, ((data, resp), g) in enumerate(zip(frames, got)):
            match = g[0] == data
            tail = g[1]
            resp_ok = not re.search(r"\b[0-9a-f]{2}\b", tail)  # no answer: no extra byte
            if resp is not None:
                resp_ok = re.search(rf"\b{resp:02x}\s*$", tail) is not None
            print(f"   frame {i}: N={len(data)} expected bytes {'MATCH' if match else 'DIFFER'}; "
                  f"response expected {('0x%02x' % resp) if resp is not None else 'none'}, "
                  f"decoded tail '{tail}' -> {'ok' if resp_ok else 'NOT SEEN'}")
            ok = ok and match and resp_ok
        # negative control: invert bit 0 of byte 0 of frame 0
        where = first_data_bit(segs, 0)
        if where is None:
            print("   negative control: frame start not found")
            ok = False
        else:
            bad = frames_of(decode(segs, where), [len(d) for d, _ in frames])
            neg = not bad or bad[0][0] != frames[0][0]
            print(f"   negative control (bit 0 of byte 0 of frame 0 inverted, seg {where[0]} "
                  f"cycle {where[1]}): decoded "
                  f"{' '.join('%02x' % x for x in bad[0][0][:8]) if bad else 'nothing'} vs expected "
                  f"{' '.join('%02x' % x for x in frames[0][0][:8])} (first 8 bytes) -> "
                  f"{'DIFFERS (good)' if neg else 'SAME (control failed)'}")
            ok = ok and neg
        print(f"   RESULT {test}: {'PASS' if ok else 'FAIL'}")
        ok_all = ok_all and ok
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
