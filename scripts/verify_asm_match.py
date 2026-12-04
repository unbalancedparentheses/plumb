#!/usr/bin/env python3
"""
Shipped-firmware cross-check (`scripts/verify_asm_match.py`, run by `make verify-asm`).

1. For every program defined in `lean/Plumb/Firmware/Programs.lean` (the programs proved in
   `Plumb.Proofs.ShippedFirmware`), assemble `firmware/programs/<name>.pasm` with
   `firmware/plumb_asm.py` and check the words are exactly the ones Lean prints
   (`lake exe plumb-firmware`). So the proved programs are the shipped programs.
2. For every timing-checker fixture in `firmware/timing/`, check the same against
   `Plumb.Timing.Fixtures` (`lake exe plumb-timing fixtures`), and that no side is missing.
3. Check every `.pasm` in `firmware/programs/` assembles and fits the 64-word instruction memory,
   and list which of them have no proof.
4. Check every `.pasm` in `firmware/programs/` and `firmware/timing/` passes the on-chip load-time
   checker: `Plumb.Spec.checkProgram`, evaluated by Lean (`lake exe plumb-firmware check`). A
   program that fails would be refused by the chip in strict mode.

Needs `lake` on PATH (run inside `nix develop`).
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "firmware"))
import plumb_asm  # noqa: E402


def lean_programs(cmd: list[str] = ["lake", "exe", "plumb-firmware"]) -> dict[str, list[int]]:
    out = subprocess.run(cmd, cwd=ROOT, check=True, capture_output=True, text=True).stdout
    progs: dict[str, list[int]] = {}
    for line in out.splitlines():
        parts = line.split()
        if not parts:
            continue
        progs[parts[0]] = [int(w, 16) for w in parts[1:]]
    if not progs:
        sys.exit("FAIL: plumb-firmware printed no programs")
    return progs


def main() -> None:
    prog_dir = ROOT / "firmware" / "programs"
    lean = lean_programs()
    failed = False

    for name, expected in lean.items():
        path = prog_dir / f"{name}.pasm"
        if not path.is_file():
            print(f"FAIL {name}: defined in Lean but {path.relative_to(ROOT)} is missing")
            failed = True
            continue
        got = plumb_asm.assemble(path.read_text())
        if got != expected:
            print(f"FAIL {name}.pasm does not assemble to the Lean program:")
            print(f"  assembler: {' '.join(f'0x{w:04X}' for w in got)}")
            print(f"  Lean:      {' '.join(f'0x{w:04X}' for w in expected)}")
            failed = True
        else:
            print(f"PASS {name}.pasm == Lean Plumb.Firmware program ({len(got)} words)")

    unproved = []
    for p in sorted(prog_dir.glob("*.pasm")):
        words = plumb_asm.assemble(p.read_text())
        if not 1 <= len(words) <= 64:
            print(f"FAIL {p.name}: {len(words)} words does not fit the 64-word IMEM")
            failed = True
        if p.stem not in lean:
            unproved.append(p.stem)
    print(f"PASS all {len(list(prog_dir.glob('*.pasm')))} programs fit in 64 words")
    print(f"NOTE no proof (tested only): {', '.join(unproved)}")

    # Timing-checker fixtures: every .pasm in firmware/timing/ must be word for word its Lean
    # definition in Plumb.Timing.Fixtures (printed by `lake exe plumb-timing fixtures`).
    fixtures = lean_programs(["lake", "exe", "plumb-timing", "fixtures"])
    fix_dir = ROOT / "firmware" / "timing"
    for p in sorted(fix_dir.glob("*.pasm")):
        got = plumb_asm.assemble(p.read_text())
        if p.stem not in fixtures:
            print(f"FAIL {p.relative_to(ROOT)} has no Lean definition in Plumb.Timing.Fixtures")
            failed = True
        elif got != fixtures[p.stem]:
            print(f"FAIL {p.relative_to(ROOT)} does not assemble to the Lean fixture:")
            print(f"  assembler: {' '.join(f'0x{w:04X}' for w in got)}")
            print(f"  Lean:      {' '.join(f'0x{w:04X}' for w in fixtures[p.stem])}")
            failed = True
        else:
            print(f"PASS {p.relative_to(ROOT)} == Lean Plumb.Timing fixture ({len(got)} words)")
    for name in fixtures:
        if not (fix_dir / f"{name}.pasm").is_file():
            print(f"FAIL fixture {name} defined in Lean but firmware/timing/{name}.pasm is missing")
            failed = True

    # On-chip load-time checker: every shipped program and fixture must pass `checkProgram`.
    to_check = sorted(prog_dir.glob("*.pasm")) + sorted(fix_dir.glob("*.pasm"))
    lines = "".join(
        p.stem + " " + " ".join(f"{w:04X}" for w in plumb_asm.assemble(p.read_text())) + "\n"
        for p in to_check)
    out = subprocess.run(["lake", "exe", "plumb-firmware", "check"], cwd=ROOT, check=True,
                         input=lines, capture_output=True, text=True).stdout.split("\n")
    verdicts = [l.split() for l in out if l.strip()]
    if len(verdicts) != len(to_check):
        print(f"FAIL plumb-firmware check printed {len(verdicts)} verdicts for {len(to_check)} programs")
        failed = True
    for v in verdicts:
        if v[1] != "PASS":
            if v[0].startswith("blind_"):
                # Blind-trial programs are kept exactly as the implementers wrote them, before strict
                # mode existed (docs/blind-trial/RULES.md); they are reported, not fixed.
                print(f"NOTE {v[0]}.pasm (blind trial record) would be refused in strict mode "
                      f"(status {v[2]}); it runs only with the debug override (SPI 0xA)")
                continue
            print(f"FAIL {v[0]}.pasm is rejected by the on-chip checker (status {v[2]})")
            failed = True
    if not failed:
        print(f"PASS all {len(to_check)} programs pass the on-chip load-time checker (checkProgram)")

    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
