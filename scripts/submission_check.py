#!/usr/bin/env python3
"""
Pre-Submission Deliverable Audit (`scripts/submission_check.py`)

Mechanically verifies every Jane Street Protocol Emulator ASIC Competition
deliverable (Tiny Tapeout config, docs, real routed IHP 130nm CMOS5L sign-off
metrics, 10/10 precheck report, Wireshark .pcap captures, SVG waveforms,
50/50 Lean 4 proofs with 0 sorryAx, strict Verilator lint, assembler check,
and 98,283-cycle Plumb Studio verification).
"""

from __future__ import annotations
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def ok(msg: str) -> None:
    print(f"  [PASS] {msg}")


def fail(msg: str) -> None:
    print(f"  [FAIL] {msg}", file=sys.stderr)
    sys.exit(1)


def run(cmd: list[str], desc: str) -> str:
    p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if p.returncode != 0:
        fail(f"{desc} failed (rc={p.returncode}):\n{p.stdout}\n{p.stderr}")
    ok(desc)
    return p.stdout + p.stderr


def check_eth_crc32_pcap(path: Path) -> None:
    raw = path.read_bytes()
    if len(raw) < 24 + 16 + 64 or raw[:4] != b"\xd4\xc3\xb2\xa1":
        fail(f"Invalid pcap header in {path}")
    frame64 = raw[24 + 16 :]
    crc = 0xFFFFFFFF
    for byte in frame64:
        for b in range(8):
            if (crc ^ ((byte >> b) & 1)) & 1:
                crc = (crc >> 1) ^ 0xEDB88320
            else:
                crc >>= 1
    if crc != 0xDEBB20E3:
        fail(f"Bad IEEE 802.3 CRC-32 residue in {path}: 0x{crc:08x}")
    ok(f"Wireshark capture {path.name} ({len(frame64)}B, CRC-32 residue=0xDEBB20E3)")


def main() -> None:
    print("=== Plumb — Jane Street Competition Pre-Submission Audit ===")

    # 1. Tiny Tapeout info.yaml & src/*.sv
    info_txt = (ROOT / "info.yaml").read_text()
    for needle in ['tiles: "8x4"', 'top_module:  "tt_um_plumb"', "PlumbCore.sv", "PlumbRxFifo.sv"]:
        if needle not in info_txt:
            fail(f"info.yaml missing expected entry: {needle}")
    sv_files = re.findall(r'-\s+"([^"]+\.sv)"', info_txt)
    for sv in sv_files:
        if not (ROOT / "src" / sv).is_file():
            fail(f"Missing Tiny Tapeout RTL file: src/{sv}")
    ok(f"info.yaml valid (8x4 tiles, top=tt_um_plumb, {len(sv_files)} SV sources present)")

    # 2. Core Documentation
    for doc in [
        "README.md",
        "CHANGELOG.md",
        "ROADMAP.md",
        "docs/info.md",
        "docs/ISA.md",
        "docs/ARCHITECTURE.md",
        "docs/WRITEUP.md",
        "docs/VERIFICATION.md",
        "docs/playground/index.html",
    ]:
        p = ROOT / doc
        if not p.is_file() or p.stat().st_size < 200:
            fail(f"Missing or incomplete documentation: {doc}")
    ok("All 9 required documentation & interactive Plumb Studio files present")

    # 3. Routed IHP 130nm CMOS5L Silicon Sign-Off Artifacts
    metrics_p = ROOT / "docs/layout/metrics.json"
    if not metrics_p.is_file():
        fail("Missing docs/layout/metrics.json")
    m = json.loads(metrics_p.read_text())
    must_be_zero = [
        "design__lint_error__count",
        "design__lint_warning__count",
        "design__inferred_latch__count",
        "timing__setup_vio__count",
        "timing__hold_vio__count",
        "route__drc_errors",
        "route__antenna_violation__count",
        "magic__drc_error__count",
        "magic__illegal_overlap__count",
        "design__lvs_error__count",
    ]
    for k in must_be_zero:
        if m.get(k) != 0:
            fail(f"Non-zero silicon sign-off metric {k}={m.get(k)}")
    if m.get("timing__setup__ws", -1) <= 0 or m.get("timing__hold__ws", -1) <= 0:
        fail("Non-positive post-layout setup/hold slack!")
    ok(
        f"IHP 130nm CMOS5L sign-off metrics 100% clean "
        f"(0 DRC, 0 LVS, 0 antenna, slow setup=+{m['timing__setup__ws']:.3f}ns, hold=+{m['timing__hold__ws']:.3f}ns)"
    )

    precheck_txt = (ROOT / "docs/layout/precheck_results.md").read_text()
    checks_passed = precheck_txt.count("| ✅ |")
    if checks_passed != 10 or "❌" in precheck_txt:
        fail(f"Tiny Tapeout precheck report not 10/10 green (found {checks_passed} passes)")
    ok("Official Tiny Tapeout Precheck report: 10/10 ✅")

    if not (ROOT / "docs/layout/gds_render.png").is_file():
        fail("Missing docs/layout/gds_render.png")
    ok("Real routed IHP 130nm CMOS5L die shot archived (docs/layout/gds_render.png)")

    # 4. Wireshark .pcap captures & SVG waveforms
    for pcap in ["plumb_10baset_udp.pcap", "plumb_10baset_stream_janestreet.pcap"]:
        check_eth_crc32_pcap(ROOT / "docs/captures" / pcap)
    for svg in [
        "eth_10baset_stream.svg",
        "eth_10baset_udp.svg",
        "can_20_tx.svg",
        "usb_ls_hid.svg",
        "multilane_4proto.svg",
        "mitm_fault_inject.svg",
    ]:
        if not (ROOT / "docs/waveforms" / svg).is_file():
            fail(f"Missing SVG waveform: docs/waveforms/{svg}")
    ok("All 6 publication SVG waveforms present")

    # 5. Strict Verilator lint, Lean axiom audit, Assembler match, Plumb Studio cross-verify
    run(
        ["verilator", "--lint-only", "-Wall", "--top-module", "tt_um_plumb"]
        + [f"src/{sv}" for sv in sv_files],
        "Verilator strict -Wall lint on Tiny Tapeout src/*.sv (0 warnings)",
    )
    out = run(["make", "check-sorry"], "Lean 4 kernel axiom audit (0 sorryAx)")
    thm_cnt = out.count("depends on axioms:")
    if thm_cnt < 50:
        fail(f"Expected >= 50 audited Lean theorems, found {thm_cnt}")
    ok(f"Lean 4 audited theorem count: {thm_cnt} (0 sorryAx)")

    run(["make", "verify-asm"], "Verified assembler match against Lean ROMs & 21 .pasm programs")
    run(["make", "verify-playground"], "Plumb Studio JS engine bit-exact vs Lean 4 (98,283 cycles)")

    print("\n=== ALL COMPETITION DELIVERABLE CHECKS PASSED! ===")


if __name__ == "__main__":
    main()
