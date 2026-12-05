#!/usr/bin/env python3
"""
Timing contracts (`scripts/timing_check.py`, run by `make timing-check`).

For every entry in `firmware/timing/contracts.json`, assemble the program with
`firmware/plumb_asm.py` and run the verified timing checker on it (`lake exe plumb-timing`, the
compiled `Plumb.Timing.checkRx` / `checkTx`, proved sound for every program in
`lean/Plumb/Timing/`). Prints the checker's diagnostic for each contract.

Kind `sched` (`lake exe plumb-timing sched`, `Plumb.Timing.checkProgram`, proved sound by
`Plumb.Timing.cert_from_reset` / `sched_edge`) prints the program's proved edge schedule; if the
entry names a `golden` file, the printed schedule must match it byte for byte (`--update` rewrites
the golden files instead), so a change to a program's timing shows up as a diff.

A failing contract is an error, unless the entry says `"expect": "fail"` with a `reason` (a known
bug whose fix ships separately); such an entry is an error if it passes, so it cannot go stale.

Usage (needs `lake` on PATH, e.g. inside `nix develop`):
    scripts/timing_check.py [--update] [contracts.json]
    scripts/timing_check.py --program P.pasm rx pin=0 head=0 data=8 stop=1 plo=7.9 phi=8.5
    scripts/timing_check.py --program P.pasm tx pin=0 head=3 bit=8 data=8 stop=1
    scripts/timing_check.py --program P.pasm sched heads=11 valid=2
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "firmware"))
import plumb_asm  # noqa: E402

KEYS = ("pin", "head", "data", "stop", "plo", "phi", "bit", "heads", "valid")
SHOWN = 3  # lines of a golden-checked schedule echoed to the log


def checker_cmd(program: Path, kind: str, params: list[str]) -> list[str]:
    words = plumb_asm.assemble(program.read_text())
    return ["lake", "exe", "plumb-timing", kind, *params, *(f"{w:04x}" for w in words)]


def run_checker(program: Path, kind: str, params: list[str]) -> int:
    return subprocess.run(checker_cmd(program, kind, params), cwd=ROOT).returncode


def run_golden(program: Path, kind: str, params: list[str], golden: Path, update: bool) -> int:
    """Run the checker, echo the head of its output, compare it with `golden`.
    Returns the checker's exit code, or 3 on a mismatch."""
    r = subprocess.run(checker_cmd(program, kind, params), cwd=ROOT, capture_output=True,
                       text=True)
    lines = r.stdout.splitlines()
    for line in lines[:SHOWN]:
        print(line)
    if len(lines) > SHOWN + 1:
        print(f"  ... ({len(lines) - SHOWN - 1} more lines in {golden.relative_to(ROOT)})")
    if len(lines) > SHOWN:
        print(lines[-1])
    if r.stderr:
        print(r.stderr, end="")
    if r.returncode not in (0, 1):
        return r.returncode
    if update:
        golden.parent.mkdir(parents=True, exist_ok=True)
        golden.write_text(r.stdout)
        print(f"updated {golden.relative_to(ROOT)}")
    elif not golden.exists() or golden.read_text() != r.stdout:
        print(f"ERROR: schedule differs from {golden.relative_to(ROOT)} "
              "(rerun with --update if the change is intended)")
        return 3
    return r.returncode


def main() -> None:
    args = sys.argv[1:]
    if args[:1] == ["--program"]:
        sys.exit(run_checker(Path(args[1]), args[2], args[3:]))
    update = "--update" in args
    args = [a for a in args if a != "--update"]
    path = Path(args[0]) if args else ROOT / "firmware" / "timing" / "contracts.json"
    entries = json.loads(path.read_text())["contracts"]
    errors = 0
    for e in entries:
        params = [f"{k}={','.join(map(str, v)) if isinstance(v, list) else v}"
                  for k in KEYS if k in e for v in [e[k]]]
        print(f"== {e['program']} ({e['kind']})" + (f": {e['note']}" if "note" in e else ""),
              flush=True)
        if "golden" in e:
            rc = run_golden(ROOT / e["program"], e["kind"], params, ROOT / e["golden"], update)
        else:
            rc = run_checker(ROOT / e["program"], e["kind"], params)
        if rc == 3:
            errors += 1
        elif rc not in (0, 1):
            print("ERROR: checker did not run")
            errors += 1
        elif e.get("expect") == "fail":
            if rc == 0:
                print("ERROR: expected to fail (known bug) but passes: update contracts.json")
                errors += 1
            else:
                print(f"XFAIL: {e['reason']}")
        elif rc != 0:
            print("ERROR: timing contract violated")
            errors += 1
        print(flush=True)
    if errors:
        sys.exit(f"timing-check: {errors} error(s)")
    print(f"timing-check: all {len(entries)} contracts as expected")


if __name__ == "__main__":
    main()
