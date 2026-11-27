#!/usr/bin/env python3
"""
Sync Sparkle-generated SystemVerilog (`rtl/gen/*.sv`) + `rtl/tt_um_plumb.sv`
into Tiny Tapeout's `./src/` directory with clean module-matching filenames
and lint-clean ASIC flip-flop declarations (no `PROCASSINIT` / `DECLFILENAME`
/ `UNUSEDSIGNAL` warnings under `verilator --lint-only -Wall` and `iverilog -g2012`).

Every transformed module is verified equivalent to the original Sparkle output
via Yosys SAT equivalence in `test/run_yosys_checks.sh`.
"""

from __future__ import annotations
import re
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC_DIR = ROOT / "src"
GEN_DIR = ROOT / "rtl" / "gen"

MODULE_MAP = {
    "plumb_lane.sv": "Plumb_RTL_plumbLane.sv",
    "plumb_codec.sv": "Plumb_RTL_plumbCodec.sv",
    "plumb_codec_step.sv": "Plumb_RTL_codecStepSig.sv",
    "plumb_pin_xbar.sv": "Plumb_RTL_route16Sig.sv",
    "plumb_event_xbar.sv": "Plumb_RTL_eventXbarSig.sv",
}


def sanitize_sparkle_sv(text: str, module_name: str) -> str:
    # 1. Remove redundant declaration initializers on resettable registers
    #    (ASIC FFs reset exclusively from `rst`; avoids Verilator PROCASSINIT & Icarus issues)
    text = re.sub(
        r"^(\s*logic\s+(?:\[\d+:\d+\]\s+)?_tmp_loop_body_\d+)\s*=\s*[^;]+;",
        r"\1;",
        text,
        flags=re.MULTILINE,
    )
    # 2. In Plumb_RTL_plumbCodec, consume unused upper response slice [65:48] cleanly
    if module_name == "Plumb_RTL_plumbCodec.sv" and "_unused_codec_resp" not in text:
        text = text.replace(
            "endmodule",
            "    wire _unused_codec_resp = &{_gen_stepped[65:48], 1'b0};\n\nendmodule",
        )
    return text


def main() -> None:
    SRC_DIR.mkdir(parents=True, exist_ok=True)
    for src_name, dst_name in MODULE_MAP.items():
        raw = (GEN_DIR / src_name).read_text()
        clean = sanitize_sparkle_sv(raw, dst_name)
        (SRC_DIR / dst_name).write_text(clean)
        print(f"Synced rtl/gen/{src_name} -> src/{dst_name}")

    shutil.copyfile(ROOT / "rtl" / "tt_um_plumb.sv", SRC_DIR / "tt_um_plumb.sv")
    print("Synced rtl/tt_um_plumb.sv -> src/tt_um_plumb.sv")


if __name__ == "__main__":
    main()
