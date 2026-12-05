#!/usr/bin/env python3
"""Judge's outside-decoder check for the DALI blind trial: decode the checker test's pin
captures with sigrok's `dali` decoder and compare with what the test logged it sent and answered.

Usage:
  python3 -I docs/blind-trial/dali/judge_sigrok_dali.py <capture dir> <cocotb log>

Follows scripts/sigrok_check.py: only the stretches where the lanes run (ui_in[7] = 0) are
decoded, one sample per chip cycle (VCD in ns, `-I vcd:downsample=20`, 50 MHz). The channel is
the wired-AND DALI bus on uio[0]: low while the chip pulls it low (uio_oe[0] = 1 and
uio_out[0] = 0) or the far end (the checker's gear model, seen on uio_in[0]) pulls it low.
The decoder runs with its default polarity (active-low: idle high, the logic-level bus).

For each transaction (a run segment in which the chip pulls the bus low), in order, the expected
decode is taken from the test log line `Tnn: FF <hex> ... answer <kind> 0x<dd> ...`:
  * 16-bit forward frame: `Raw data: <address byte>` then `Raw data: <opcode byte>`;
  * a valid answer: `Reply: <dd>`; any other answer kind: no `Reply`.
  * 24-bit frames: the pinned decoder decodes only 17-bit (forward) and 9-bit (backward) frames
    (handle_bits is called for len(bits) in (17, 9) only), so no forward annotation is expected;
    this is reported, not counted as a pass of the frame content.
Negative controls: one Manchester bit cell of a forward frame (or backward frame) has its two
halves swapped, i.e. one data bit flipped with valid coding; the decode must differ.
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Tuple

CYCLE_NS = 20
HALF = 20_833                       # the program's half bit, cycles (INTERFACE.md)
BIT = 41_666


def read_bus(path: Path) -> Tuple[List[Tuple[int, int, int]], int]:
    """Return [(cycle, ui7, bus)] at every change, and the end cycle."""
    want = {"ui7", "uiooe0", "uioout0", "uioin0"}
    ids: Dict[str, str] = {}
    cur = {k: 0 for k in want}
    out: List[Tuple[int, int, int]] = []
    t = 0
    end = 0

    def val() -> Tuple[int, int]:
        chip_low = cur["uiooe0"] and not cur["uioout0"]
        return cur["ui7"], 0 if (chip_low or not cur["uioin0"]) else 1

    last = None
    pending = False
    with path.open() as f:
        for line in f:
            if line.startswith("$var"):
                p = line.split()
                if p[4] in want:
                    ids[p[3]] = p[4]
                continue
            if line[0] == "#":
                if pending:
                    v = val()
                    if v != last:
                        out.append((t, *v))
                        last = v
                    pending = False
                t = int(line[1:]) // CYCLE_NS
                end = t
                continue
            if line[0] in "01":
                k = ids.get(line[1:].strip())
                if k:
                    cur[k] = int(line[0])
                    pending = True
    return out, end


def segments(changes: List[Tuple[int, int, int]], end: int) -> List[Tuple[int, List[Tuple[int, int]]]]:
    """ui7 = 0 stretches: [(start cycle, [(cycle rel. to start, bus)])]; with chip/gear edges."""
    segs = []
    cur: Optional[List[Tuple[int, int]]] = None
    t0 = 0
    times = [c[0] for c in changes] + [end]
    for i, (t, ui7, bus) in enumerate(changes):
        if ui7 == 0:
            if cur is None:
                cur, t0 = [], t
            cur.append((t - t0, bus))
        if ui7 == 1 and cur is not None:
            cur.append((t - t0, None))          # end marker
            segs.append((t0, cur))
            cur = None
    if cur is not None:
        cur.append((end - t0, None))
        segs.append((t0, cur))
    return [(t0, s) for t0, s in segs if s[-1][0] >= 16]


def write_vcd(path: Path, seg: List[Tuple[int, Optional[int]]]) -> None:
    with path.open("w") as f:
        f.write("$timescale 1 ns $end\n$scope module p $end\n$var wire 1 ! dali $end\n"
                "$upscope $end\n$enddefinitions $end\n")
        prev = None
        for t, b in seg:
            if b is None:
                f.write(f"#{t * CYCLE_NS}\n")
            elif b != prev:
                f.write(f"#{t * CYCLE_NS}\n{b}!\n")
                prev = b


def sr_cmd() -> List[str]:
    return ["sigrok-cli"] if shutil.which("sigrok-cli") else \
        ["nix", "shell", "nixpkgs#sigrok-cli", "-c", "sigrok-cli"]


def decode(seg, td: Path, k: int) -> List[str]:
    p = td / f"seg{k}.vcd"
    write_vcd(p, seg)
    res = subprocess.run(sr_cmd() + ["-I", "vcd:downsample=20", "-i", str(p), "-P", "dali:dali=p.dali",
                                      "--protocol-decoder-ann-class"],
                         capture_output=True, text=True)
    lines = [l for l in res.stdout.splitlines() if l.strip()]
    if res.returncode or res.stderr.strip():
        lines.append(f"[sigrok-cli rc={res.returncode} stderr: {res.stderr.strip()[:300]}]")
    return lines


def flip_bit(seg, frame_start: int, bit_index: int, half: int = HALF):
    """Swap the two halves of Manchester bit `bit_index` (0 = start bit) of the frame whose start
    bit's falling edge is at frame_start (segment-relative cycles): a one-bit change with valid
    coding. Works on a level-per-cycle view and rebuilds the change list."""
    end = seg[-1][0]
    lvl = []                                 # (t, level) runs
    a, b = frame_start + bit_index * 2 * half, frame_start + (bit_index + 1) * 2 * half

    def level_at(t):
        v = 1
        for tt, bb in seg:
            if tt > t:
                break
            if bb is not None:
                v = bb
        return v
    first = [level_at(a + i) for i in (half // 2, half + half // 2)]
    out = []
    for t, bb in seg:
        if bb is None or t < a or t >= b:
            out.append((t, bb))
    # inside [a, b): first half takes the old second half's level and vice versa
    out += [(a, first[1]), (a + half, first[0]), (b, level_at(b))]
    out.sort(key=lambda x: (x[0], x[1] is None))
    merged = []
    for t, bb in out:
        if merged and merged[-1][0] == t and bb is not None and merged[-1][1] is not None:
            merged[-1] = (t, bb)
        else:
            merged.append((t, bb))
    if merged[-1][1] is not None or merged[-1][0] != end:
        merged = [m for m in merged if m[1] is not None] + [(end, None)]
    return merged


def first_fall(seg, after: int = 0) -> Optional[int]:
    prev = 1
    for t, b in seg:
        if b is None:
            continue
        if t >= after and prev == 1 and b == 0:
            return t
        prev = b
    return None


def parse_log(log: Path) -> Dict[str, List[dict]]:
    """test name -> [{'tag','frame','kind','data'}] in order, from the checker test's log."""
    tests: Dict[str, List[dict]] = {}
    cur = None
    rx = re.compile(r"(\w+): FF ([0-9a-f]+) \[.*?answer (\w+) 0x([0-9a-f]{2}) .*-> status 0x([0-9a-f]{2}) data 0x([0-9a-f]{2})")
    for line in log.read_text(errors="replace").splitlines():
        m = re.search(r"running test_blind_dali_checker\.(\w+)", line)
        if m:
            cur = m.group(1)
            tests[cur] = []
            continue
        if cur and "aborted frame: status" in line:
            tests[cur].append({"tag": "abort", "frame": None, "kind": "abort", "data": None})
        m = rx.search(line)
        if m and cur:
            tests[cur].append({"tag": m.group(1), "frame": bytes.fromhex(m.group(2)), "kind": m.group(3),
                               "data": int(m.group(4), 16), "status": m.group(5), "rdata": m.group(6)})
    return tests


def expected_lines(tr: dict) -> List[str]:
    e = []
    if tr["frame"] is not None and len(tr["frame"]) == 2:
        e += [f"Raw data: {tr['frame'][0]:02X}", f"Raw data: {tr['frame'][1]:02X}"]
    if tr["kind"] == "valid":
        e.append(f"Reply: {tr['data']:02X}")
    return e


def got_lines(lines: List[str]) -> List[str]:
    return [m.group(1) for l in lines for m in [re.search(r"^dali-1: raw: ((Raw data|Reply): [0-9A-F]{2})$", l)] if m]


def main() -> int:
    cap_dir, log = Path(sys.argv[1]), Path(sys.argv[2])
    tests = parse_log(log)
    ok_all = True
    with tempfile.TemporaryDirectory() as tds:
        td = Path(tds)
        for name, trs in tests.items():
            f = cap_dir / f"{name}.vcd"
            print(f"\n## {name} ({f})")
            if not f.exists():
                print("  no capture"); ok_all = False; continue
            changes, end = read_bus(f)
            segs = [(t0, s) for t0, s in segments(changes, end)
                    if any(b == 0 for _, b in s if b is not None)]
            print(f"  {len(segs)} run segments with bus activity, {len(trs)} transactions in the log")
            neg_done = {"forward": False, "backward": False}
            for k, ((t0, seg), tr) in enumerate(zip(segs, trs)):
                lines = decode(seg, td, k)
                exp, got = expected_lines(tr), got_lines(lines)
                fields = [l.split(": ", 2)[2] for l in lines
                          if re.match(r"dali-1: (startbit|sbit|ybit|address|command|reply): ", l)]
                errs = [l for l in lines if l.startswith("[sigrok-cli")]
                c = len(tr["frame"]) if tr["frame"] is not None else 0
                if tr["kind"] == "abort":
                    ok = None
                elif c == 3:
                    ok = (got == exp)          # no forward annotation expected (decoder: 16-bit only)
                else:
                    ok = (got == exp)
                verdict = {True: "MATCH", False: "MISMATCH", None: "(abort, reported)"}[ok]
                if ok is False:
                    ok_all = False
                fr = tr["frame"].hex() if tr["frame"] is not None else "ff (C=2, 1 byte)"
                print(f"  [{tr['tag']}] seg@{t0} sent {fr} answer {tr['kind']}"
                      f"{' 0x%02x' % tr['data'] if tr['kind'] == 'valid' else ''}: expected {exp} got {got} -> {verdict}")
                print(f"      fields: {fields}" + (f" SIGROK-CLI: {errs}" if errs else ""))
                # negative controls, on the first 16-bit valid-answer transaction
                if ok and c == 2 and tr["kind"] == "valid" and not neg_done["forward"]:
                    ff = first_fall(seg)
                    bad = flip_bit(seg, ff, 4)          # address byte bit 4 (start bit = 0)
                    bl = got_lines(decode(bad, td, 1000 + k))
                    print(f"  NEGATIVE CONTROL (forward frame, data bit 4 of the address byte flipped):"
                          f" got {bl} -> decoded differently: {bl != got}")
                    ok_all &= bl != got
                    bf = first_fall(seg, ff + 17 * BIT + 4 * BIT)
                    if bf is not None:
                        rise = next(t for t, b in seg if b == 1 and t > bf)
                        h = rise - bf                   # the gear's half bit, from the start bit
                        bad2 = flip_bit(seg, bf, 3, h)  # backward frame: data bit 3
                        bl2 = got_lines(decode(bad2, td, 2000 + k))
                        print(f"  NEGATIVE CONTROL (backward frame at {bf}, half bit {h} cycles, data bit 3 flipped):"
                              f" got {bl2} -> decoded differently: {bl2 != got}")
                        ok_all &= bl2 != got
                    neg_done["forward"] = True
            if len(segs) != len(trs):
                print(f"  WARNING: {len(segs)} segments vs {len(trs)} transactions")
                for t0, seg in segs[len(trs):]:
                    print(f"  extra seg@{t0}: {got_lines(decode(seg, td, 9999))}")
    print(f"\nALL MATCH: {ok_all}")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
