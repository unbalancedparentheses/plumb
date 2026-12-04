#!/usr/bin/env python3
"""
Timing contracts (`scripts/timing_check.py`, run by `make timing-check`).

For every entry in `firmware/timing/contracts.json`, assemble the program with
`firmware/plumb_asm.py` and run the verified timing checker on it (`lake exe plumb-timing`, the
compiled `Plumb.Timing.checkRx` / `checkTx`, proved sound for every program in
`lean/Plumb/Timing/`). Prints the checker's diagnostic for each contract.

A failing contract is an error, unless the entry says `"expect": "fail"` with a `reason` (a known
bug whose fix ships separately); such an entry is an error if it passes, so it cannot go stale.

Usage (needs `lake` on PATH, e.g. inside `nix develop`):
    scripts/timing_check.py [contracts.json]
    scripts/timing_check.py --program P.pasm rx pin=0 head=0 data=8 stop=1 plo=7.9 phi=8.5
    scripts/timing_check.py --program P.pasm tx pin=0 head=3 bit=8 data=8 stop=1
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "firmware"))
import plumb_asm  # noqa: E402

KEYS = ("pin", "head", "data", "stop", "plo", "phi", "bit")


def run_checker(program: Path, kind: str, params: list[str]) -> int:
    words = plumb_asm.assemble(program.read_text())
    cmd = ["lake", "exe", "plumb-timing", kind, *params, *(f"{w:04x}" for w in words)]
    return subprocess.run(cmd, cwd=ROOT).returncode


def main() -> None:
    args = sys.argv[1:]
    if args[:1] == ["--program"]:
        sys.exit(run_checker(Path(args[1]), args[2], args[3:]))
    path = Path(args[0]) if args else ROOT / "firmware" / "timing" / "contracts.json"
    entries = json.loads(path.read_text())["contracts"]
    errors = 0
    for e in entries:
        params = [f"{k}={e[k]}" for k in KEYS if k in e]
        print(f"== {e['program']} ({e['kind']})" + (f": {e['note']}" if "note" in e else ""),
              flush=True)
        rc = run_checker(ROOT / e["program"], e["kind"], params)
        if rc not in (0, 1):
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
