#!/usr/bin/env python3
"""Judge's outside-decoder step for the cec blind trial (not part of the firmware or checker).

  python3 -I docs/blind-trial/cec/judge_sigrok_cec.py <capture dir>

Reads the run-length pin captures written by judge_cec_capture.py (<test>.rle: cycle, ui_in[7],
CEC line, uio_oe[0], uio_out[0]) and decodes them with sigrok's `cec` decoder the way
scripts/sigrok_check.py does: only stretches with ui_in[7] = 0, one sample per chip cycle
(VCD timestamps cycle * 20 ns, `-I vcd:downsample=20`, 50 MHz). The channel is the wired-AND
bus view of uio[0]: low while Plumb pulls it low (uio_oe[0] = 1, uio_out[0] = 0) or the
checker's follower / second initiator pulls it low. The script also checks that this line is
low whenever Plumb's driver is on and that Plumb never drives the pad high.

Then, per test, the decoder's frame lines ("sections" row) must equal the expected frames in
order, with ACK / NACK, and no warning may appear. Two negative controls on test a's capture:
  1. one data bit flipped: the low time of the 2nd data bit of `40 44 41 05`'s second block
     (0x44, bit 6 = 1) is stretched from ~0.6 ms to 1.5 ms (a logical 0); the frame must decode
     differently (expected 40:04:41:05);
  2. scripts/sigrok_check.py style: the line inverted for one bit period (2.4 ms) starting half a
     bit after the middle edge of the busiest segment; the expected decode must no longer match.
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import List, Tuple

CYCLE_NS = 20
BIT = 120_000  # 2.4 ms

# Expected frames (hex bytes, ACK/NACK as the bus shows them), from the checker's test table.
FRAMES = {
    "test_cec_a_directed_and_broadcast": [
        ("40", "ACK"), ("40:44:41:05", "ACK"), ("4f:36", "ACK"), ("40:8f", "NACK"),
        ("48", "NACK"), ("4f", "NACK")],
    "test_cec_b_streamed_16_blocks": [
        (":".join(f"{b:02x}" for b in [0x40, 0x47] + list(b"PLUMB CEC 16B") + [0x21]), "ACK")],
    "test_cec_c_streamed_nack_and_reject": [
        ("40:64:48:45:4c", "NACK"), ("4f:84:10", "NACK"), ("4f:87:00:0c:03", "ACK")],
    "test_cec_d_arbitration": [("30", "ACK"), ("40:04", "ACK"), ("40:9f", "ACK")],
}

Run = Tuple[int, int]  # (start cycle, line level), run-length


def sr() -> List[str]:
    return ["sigrok-cli"] if shutil.which("sigrok-cli") else ["nix", "shell", "nixpkgs#sigrok-cli", "-c", "sigrok-cli"]


def read_rle(path: Path):
    rows = []
    end = None
    for ln in path.read_text().split("\n"):
        p = ln.split()
        if not p:
            continue
        if p[1] == "end":
            end = int(p[0])
        else:
            rows.append((int(p[0]),) + tuple(int(x) for x in p[1:]))
    return rows, end


def electrical(rows) -> List[str]:
    bad = []
    for c, ui7, line, oe, out in rows:
        if oe and out:
            bad.append(f"cycle {c}: Plumb drives uio[0] high")
        if oe and line:
            bad.append(f"cycle {c}: Plumb pulls low but the bus line is high")
    for (c0, u0, l0, oe0, _), (c1, u1, l1, oe1, _) in zip(rows, rows[1:]):
        if u0 == 0 and u1 == 1 and oe0:
            bad.append(f"cycle {c1}: config mode entered while Plumb was pulling the line low")
    return bad


def segments(rows, end, whole: bool = False) -> List[List[Run]]:
    """Runs of the line level inside each ui7 = 0 stretch, as (cycle, level) change points,
    each segment ending with (end_cycle, None). whole=True: one segment, the bus line through
    the host's config-mode commands too (Plumb's driver is forced off then; the line is what the
    follower / other initiator do), i.e. what a device on the CEC wire sees."""
    segs, cur = [], None
    for i, (c, ui7, line, oe, out) in enumerate(rows):
        if ui7 == 0 or whole:
            if cur is None:
                cur = []
            if not cur or cur[-1][1] != line:
                cur.append((c, line))
        elif cur is not None:
            cur.append((c, None))
            segs.append(cur)
            cur = None
    if cur is not None:
        cur.append((end, None))
        segs.append(cur)
    return [s for s in segs if s[-1][0] - s[0][0] >= 16]


def write_vcd(path: Path, seg: List[Run]) -> None:
    t0 = seg[0][0]
    with path.open("w") as f:
        f.write("$timescale 1 ns $end\n$scope module p $end\n$var wire 1 ! cec $end\n"
                "$upscope $end\n$enddefinitions $end\n")
        for c, v in seg:
            if v is None:
                f.write(f"#{(c - t0) * CYCLE_NS}\n")
            else:
                f.write(f"#{(c - t0) * CYCLE_NS}\n{v}!\n")


def decode(segs: List[List[Run]]) -> List[str]:
    out = []
    with tempfile.TemporaryDirectory() as td:
        for k, seg in enumerate(segs):
            if not any(v == 0 for _, v in seg):
                continue
            p = Path(td) / f"seg{k}.vcd"
            write_vcd(p, seg)
            res = subprocess.run(sr() + ["-I", "vcd:downsample=20", "-i", str(p), "-P", "cec:cec=p.cec"],
                                 capture_output=True, text=True)
            out += [f"[seg {k} @cycle {seg[0][0]}] " + l for l in res.stdout.splitlines() if l.strip()]
            # sigrok's VCD reader notes "Suspiciously low overall change rate" for CEC's slow
            # edges at 50 MHz sampling; that is about the file, not the decode, and is dropped.
            out += [f"[seg {k}] STDERR {l}" for l in res.stderr.splitlines()
                    if l.strip() and "input/vcd:" not in l]
    return out


def frames(lines: List[str]):
    """(frame hex, section text) pairs, from the Frames and Sections rows (they come in pairs)."""
    fr = [re.sub(r"^\[.*?\] cec-1: ", "", l) for l in lines if re.search(r"cec-1: ([0-9a-f]{2})(:[0-9a-f]{2})*$", l)]
    sec = [re.sub(r"^\[.*?\] cec-1: ", "", l) for l in lines if "cec-1: HDR:" in l]
    return list(zip(fr, sec))


def warnings(lines: List[str]) -> List[str]:
    pat = r"Invalid pulse|Expected START|Expected BIT|below minimun|Incomplete byte|exceeds total|STDERR"
    return [l for l in lines if re.search(pat, l)]


def verdict(name: str, lines: List[str]) -> Tuple[bool, List[str]]:
    got = frames(lines)
    want = FRAMES[name]
    msgs = []
    ok = len(got) == len(want)
    for i in range(max(len(got), len(want))):
        g = got[i] if i < len(got) else ("-", "-")
        w = want[i] if i < len(want) else ("-", "-")
        r = g[1].rsplit("R: ", 1)[-1] if g[1] != "-" else "-"
        good = g[0] == w[0] and r == w[1]
        ok &= good
        msgs.append(f"  {'ok ' if good else 'BAD'} expected {w[0]} {w[1]:4} | decoded {g[0]} | {g[1]}")
    w = warnings(lines)
    if w:
        ok = False
        msgs += ["  warning: " + x for x in w]
    return ok, msgs


def flip_bit(segs, frame_no: int, bit_no: int) -> List[List[Run]]:
    """Stretch the low time of one bit (frame_no-th start bit counted from 0 across segments,
    then the bit_no-th bit after it, 0-based, 10 bits per block) to 75,000 cycles (1.5 ms):
    a 1 becomes a 0."""
    segs = [list(s) for s in segs]
    nstart = -1
    for s in segs:
        falls = [i for i in range(1, len(s) - 1) if s[i][1] == 0]
        for j, i in enumerate(falls):
            low = s[i + 1][0] - s[i][0]
            if 175_000 <= low <= 195_000:      # a start bit
                nstart += 1
                if nstart == frame_no:
                    k = falls[j + 1 + bit_no]
                    c0 = s[k][0]
                    assert s[k + 1][1] == 1 and s[k + 1][0] - c0 < 40_000, "chosen bit is not a 1"
                    s[k + 1] = (c0 + 75_000, 1)
                    return segs
    raise AssertionError("frame not found")


def invert_window(segs) -> List[List[Run]]:
    """scripts/sigrok_check.py style: invert one bit period starting half a bit after the
    middle edge of the busiest segment."""
    segs = [list(s) for s in segs]
    k = max(range(len(segs)), key=lambda i: len(segs[i]))
    s = segs[k]
    mid = s[len(s) // 2][0]
    a, b = mid + BIT // 2, mid + BIT // 2 + BIT
    # rebuild per-cycle level function on [a, b): invert
    def level(c):
        v = None
        for cc, vv in s:
            if cc > c:
                break
            if vv is not None:
                v = vv
        return v
    pts = sorted({cc for cc, _ in s} | {a, b})
    new = []
    for c in pts:
        if c == s[-1][0]:
            new.append((c, None))
            break
        v = level(c)
        if a <= c < b:
            v ^= 1
        if not new or new[-1][1] != v:
            new.append((c, v))
    segs[k] = new
    return segs


def main() -> int:
    d = Path(sys.argv[1])
    all_ok = True
    for name in FRAMES:
        p = d / f"{name}.rle"
        if not p.exists():
            print(f"## {name}: no capture")
            all_ok = False
            continue
        rows, end = read_rle(p)
        el = electrical(rows)
        segs = segments(rows, end)
        lines = decode(segs)
        # (A) strict scripts/sigrok_check.py view: ui7 = 0 segments, each decoded on its own.
        got_b = [l.split("cec-1: ")[1] for l in lines if re.search(r"cec-1: 0x[0-9a-f]{2}$", l)]
        want_b = [f"0x{x}" for fr, _ in FRAMES[name] for x in fr.split(":")]
        acks = [l.split("cec-1: ")[1] for l in lines if re.search(r"cec-1: (ACK|NACK)$", l)]
        okA = got_b == want_b and not warnings(lines) and not el
        print(f"## {name}: view A (ui7 = 0 segments): bytes {'match' if got_b == want_b else 'DIFFER'}; "
              f"{len(segs)} segments; ACK/NACK bits decoded: {' '.join(acks)}; complete frames: "
              f"{len(frames(lines))}; warnings: {len(warnings(lines))}; electrical issues: {len(el)}")
        for l in lines:
            if re.search(r"cec-1: (HDR:|0x|[0-9a-f]{2}(:|$)|ACK|NACK|EOM|ST$|.*(Invalid|Expected|minimun|Incomplete|exceeds))|STDERR", l):
                print("    " + l)
        # (B) the whole bus line, one segment.
        wl = decode(segments(rows, end, whole=True))
        ok, msgs = verdict(name, wl)
        ok &= not el
        all_ok &= ok
        print(f"## {name}: view B (whole line): {'PASS' if ok else 'FAIL'} ({end} cycles)")
        print("\n".join(msgs))
        for e in el:
            print("  electrical: " + e)
        if name == "test_cec_a_directed_and_broadcast":
            neg1 = decode(flip_bit(segments(rows, end, whole=True), 1, 11))   # 2nd frame, block 1, data bit 1 (0x44 bit 6 = 1)
            f1 = frames(neg1)
            print("## negative control 1 (one data bit 1 -> 0 in frame 2, block 1, bit 6):")
            print("\n".join("    " + a + " | " + b for a, b in f1))
            ok1 = len(f1) > 1 and f1[1][0] == "40:04:41:05"
            print(f"  decoded differently, as 40:04:41:05: {ok1}")
            neg2 = decode(invert_window(segments(rows, end, whole=True)))
            ok2 = not verdict(name, neg2)[0]
            print("## negative control 2 (line inverted for one bit period, sigrok_check.py style):")
            for l in neg2:
                if re.search(r"HDR:|Invalid|Expected|minimun|Incomplete|exceeds|STDERR", l):
                    print("    " + l)
            print(f"  expected decode no longer matches: {ok2}")
            all_ok &= ok1 and ok2
    print(f"\nOVERALL: {'PASS' if all_ok else 'FAIL'}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
