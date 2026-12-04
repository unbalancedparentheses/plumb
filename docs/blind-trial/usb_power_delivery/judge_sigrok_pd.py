#!/usr/bin/env python3
"""Blind trial, usb_power_delivery: the judge's outside-decoder check (criterion 3).

Decodes the pin captures of the checker's two cocotb tests with sigrok's `usb_power_delivery`
decoder and compares every packet with the message the checker's host pushed. Follows
scripts/sigrok_check.py: only the stretches where the lanes run (ui_in[7] = 0) are decoded,
one sample per chip cycle (`-I vcd:downsample=20`, 50 MHz), and CC is the bus view of uio[0]
from test/pin_capture.py (uio_out[0] while the chip drives it, else uio_in[0], the far-end
model's level). The waveform is not altered, with one addition: each run segment is followed
by 1.2 ms of idle line at the segment's last level (see IDLE_PAD).

Negative controls:
  A. one logical bit flipped: in one Source_Capabilities frame a 0 bit inside the first PDO
     becomes a 1 (a mid-bit edge is added, and the rest of the frame is inverted, as BMC
     requires; BMC is polarity-free, so every other bit is unchanged);
  B. scripts/sigrok_check.py's generic corruption: one bit-time window (166 cycles), starting
     half a bit after a mid-frame edge, inverted.

Usage: python3 -I docs/blind-trial/usb_power_delivery/judge_sigrok_pd.py build/captures_rtl
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
import tempfile
import zlib
from pathlib import Path
from typing import Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parents[3]
CHK = ROOT / "docs/blind-trial/checkers/usb_power_delivery"
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(CHK))

from sigrok_check import read_capture, run_segments, write_vcd  # noqa: E402
import pd_host as H  # noqa: E402  (only the message lists: what the host pushed)
import pd_sink as K  # noqa: E402  (only goodcrc_reply's message bytes: what the far end sent)

BIT = 166
# The decoder ends a packet only when it sees no edge for 3 UI of its own, and the wait that
# ends that gap is a 1 ms 'skip' condition: a packet whose run segment ends less than 1 ms
# after its last edge is never emitted. The checker's host enters cfg_mode 1500 cycles (30 us)
# after a TX-only frame, so without padding the decoder would drop every frame. While cfg_mode
# is on, uio_oe is forced to 0 and the far-end model holds uio_in[0] at 0, so the real line
# stays idle there; the pad reproduces that.
IDLE_PAD = 60_000


def sr_cmd() -> List[str]:
    return ["sigrok-cli"] if shutil.which("sigrok-cli") else [
        "nix", "shell", "nixpkgs#sigrok-cli", "-c", "sigrok-cli"]


def cc(r) -> int:
    return r["uio0"]


def decode_wave(w: List[int], td: Path, k: int) -> List[str]:
    p = td / f"seg{k}.vcd"
    write_vcd(p, {"cc": w + [w[-1]] * IDLE_PAD})
    res = subprocess.run(sr_cmd() + ["-I", "vcd:downsample=20", "-i", str(p), "-P",
                                     "usb_power_delivery:cc1=p.cc"], capture_output=True, text=True)
    # libsigrok's VCD input warns "Suspiciously low overall change rate ... Suggest higher
    # downsample value" because CC changes at most every 83 samples; that is expected at one
    # sample per chip cycle and is not an error. Anything else on stderr is reported.
    err = [l for l in res.stderr.splitlines() if l.strip() and not re.search(
        r"Suspiciously low overall change rate|Suggest higher downsample value", l)]
    if res.returncode != 0 or err:
        raise RuntimeError(f"sigrok-cli failed (rc {res.returncode}): {err}")
    return [l for l in res.stdout.splitlines() if l.strip()]


def packets(lines: List[str]) -> List[List[str]]:
    out: List[List[str]] = []
    for l in lines:
        t = l.split(": ", 1)[1] if ": " in l else l
        if t in ("Preamble", "Junk???") or not out:
            out.append([])
        out[-1].append(t)
    return out


def summarize(p: List[str]) -> Dict:
    s: Dict = {"sop": None, "header": None, "data": [], "crc": None, "eop": False, "warn": [],
               "type": None, "payload": [], "sym_error": 0}
    for t in p:
        if t in ("SOP", "SOP'", 'SOP"', "Hard Reset", "Cable Reset") or t.startswith("SOP"):
            s["sop"] = s["sop"] or t
        elif m := re.fullmatch(r"H:([0-9a-f]{4})", t):
            s["header"] = int(m.group(1), 16)
        elif m := re.fullmatch(r"\[(\d)\]([0-9a-f]{8})", t):
            s["data"].append(int(m.group(2), 16))
        elif m := re.fullmatch(r"CRC:([0-9a-f]{8})", t):
            s["crc"] = int(m.group(1), 16)
        elif t == "EOP":
            s["eop"] = True
        elif t == "ERROR":
            s["sym_error"] += 1
        elif re.search(r"Bad CRC|No EOP|Truncated|No start of packet", t):
            s["warn"].append(t)
        elif re.match(r"\(r\d\) ", t):
            s["type"] = t
        elif re.match(r"\[\d\] \[", t):
            s["payload"].append(t)
    return s


def expect_ok(s: Dict, msg: bytes) -> List[str]:
    """What must hold for a packet to be 'decoded to the expected frame'."""
    hdr = int.from_bytes(msg[:2], "little")
    words = [int.from_bytes(msg[2 + 4 * i:6 + 4 * i], "little") for i in range((len(msg) - 2) // 4)]
    errs = []
    if s["sop"] != "SOP":
        errs.append(f"ordered set {s['sop']}")
    if s["header"] != hdr:
        errs.append(f"header {s['header']} != {hdr:04x}")
    if s["data"] != words:
        errs.append(f"data {[hex(x) for x in s['data']]} != {[hex(x) for x in words]}")
    if s["crc"] != zlib.crc32(msg):
        errs.append(f"CRC field {s['crc']} != zlib.crc32 {zlib.crc32(msg):08x}")
    if not s["eop"]:
        errs.append("no EOP")
    if s["warn"]:
        errs.append(f"warnings {s['warn']}")
    if s["sym_error"]:
        errs.append(f"{s['sym_error']} invalid 5b symbol(s)")
    return errs


# Reply modes whose message is deliberately malformed on the wire (pd_sink.goodcrc_reply).
BROKEN_REPLIES = ("(bad_crc", "(invalid_5b", "(truncated")


def expected(capture: str) -> List[Tuple[str, bytes, bool]]:
    """(label, message bytes, is_source_frame) in wire order."""
    if capture == "test_pd_source_messages":
        return [(lbl, m, True) for lbl, m in H.tx_messages()]
    out = [("no reception requested", H.source_caps(3, 0), True)]
    for lbl, mk, mode, ui in H.RX_CASES:
        msg = mk()
        out.append((lbl, msg, True))
        if mode != "none":
            mid = (int.from_bytes(msg[:2], "little") >> 9) & 7
            _, info = K.goodcrc_reply(mid, mode, ui=ui)
            out.append((f"  far end reply ({mode}, ui={ui})", info["msg"], False))
    return out


def frame_spans(w: List[int]) -> List[Tuple[int, int]]:
    """(first edge, last edge) of each burst of edges separated by > 3 bit times."""
    e = [t for t in range(1, len(w)) if w[t] != w[t - 1]]
    spans, s0 = [], None
    for i, t in enumerate(e):
        if s0 is None:
            s0 = t
        if i + 1 == len(e) or e[i + 1] - t > 3 * BIT:
            spans.append((s0, t))
            s0 = None
    return spans


def flip_one_bit(w: List[int]) -> Optional[Tuple[List[int], int]]:
    """Make a 0 bit inside the first PDO of the frame a 1 (chip frames are on the exact grid)."""
    spans = frame_spans(w)
    if not spans:
        return None
    t0, last = spans[0]
    for j in range(84 + 20, 84 + 60):  # data object 0: header is 20 bits after preamble+SOP
        mid = t0 + BIT * j + BIT // 2
        if w[mid] == w[mid - 1] and w[mid - 1] == w[t0 + BIT * j]:  # no mid-bit edge: a 0
            v = list(w)
            for t in range(mid, last):
                v[t] ^= 1
            return v, j
    return None


def window_corrupt(w: List[int]) -> List[int]:
    e = [t for t in range(1, len(w)) if w[t] != w[t - 1]]
    t0 = e[len(e) // 2] + BIT // 2
    v = list(w)
    for t in range(t0, min(len(v), t0 + BIT)):
        v[t] ^= 1
    return v


def main() -> int:
    cap_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/captures_rtl"
    ok_all = True
    for capture in ("test_pd_source_messages", "test_pd_goodcrc_reception"):
        f = cap_dir / f"{capture}.vcd"
        segs = run_segments(read_capture(f))
        waves = [[cc(r) for r in s] for s in segs]
        print(f"## {capture}: {len(segs)} run segments (ui7 = 0), "
              f"{sum(len(s) for s in segs)} cycles")
        decoded: List[Dict] = []
        raw: List[List[str]] = []
        with tempfile.TemporaryDirectory() as td:
            for k, w in enumerate(waves):
                lines = decode_wave(w, Path(td), k)
                for p in packets(lines):
                    raw.append(p)
                    decoded.append(summarize(p))
        exp = expected(capture)
        print(f"  packets decoded: {len(decoded)}, packets expected: {len(exp)}")
        n_src_ok = 0
        for i, (lbl, msg, src) in enumerate(exp):
            s = decoded[i] if i < len(decoded) else None
            if s is None:
                print(f"  [{i}] {lbl}: MISSING")
                ok_all = ok_all and not src
                continue
            errs = expect_ok(s, msg)
            verdict = "OK" if not errs else "DIFFERS: " + "; ".join(errs)
            if not src:  # the far end's reply: broken on purpose in some modes
                broken = any(m in lbl for m in BROKEN_REPLIES)
                verdict += (" (as intended)" if bool(errs) == broken else " (NOT as intended)")
                ok_all = ok_all and bool(errs) == broken
            if src:
                n_src_ok += not errs
                ok_all = ok_all and not errs
            crc = f"{s['crc']:08x}" if s["crc"] is not None else None
            print(f"  [{i}] {lbl}: {s['type']} | {s['sop']} H:{s['header'] and format(s['header'], '04x')} "
                  f"data={[format(x, '08x') for x in s['data']]} CRC:{crc} EOP={s['eop']} "
                  f"warn={s['warn']} badsym={s['sym_error']} -> {verdict}")
            for pl in s["payload"]:
                print(f"        {pl}")
        if len(decoded) != len(exp):
            ok_all = False
            print(f"  EXTRA packets: {decoded[len(exp):]}")
        print(f"  source frames decoded to the expected message with CRC OK: "
              f"{n_src_ok}/{sum(1 for e in exp if e[2])}")

        # Negative controls on the segment holding the first Source_Capabilities frame.
        k = next(i for i, w in enumerate(waves) if frame_spans(w))
        w = waves[k]
        with tempfile.TemporaryDirectory() as td:
            base = summarize(packets(decode_wave(w, Path(td), 0))[0])
            fl = flip_one_bit(w)
            assert fl is not None
            va, j = fl
            a = [summarize(p) for p in packets(decode_wave(va, Path(td), 1))]
            vb = window_corrupt(w)
            b = [summarize(p) for p in packets(decode_wave(vb, Path(td), 2))]
        msg0 = exp[0][1]
        for name, d in ((f"A (wire bit {j} of the frame, a 0 in PDO 1, made a 1)", a),
                        ("B (sigrok_check.py window, 166 cycles inverted mid-frame)", b)):
            first = d[0] if d else None
            differs = first is None or first != base
            rejected = first is None or bool(expect_ok(first, msg0))
            print(f"  negative control {name}: "
                  f"{'no packet' if first is None else ''}"
                  f"{'' if first is None else 'H:%s data=%s CRC:%s warn=%s badsym=%d' % (first['header'] and format(first['header'], '04x'), [format(x, '08x') for x in first['data']], first['crc'] and format(first['crc'], '08x'), first['warn'], first['sym_error'])}"
                  f" -> decoded differently: {differs}, expected frame rejected: {rejected}")
            ok_all = ok_all and differs and rejected
        print()
    print("RESULT:", "PASS" if ok_all else "FAIL")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
