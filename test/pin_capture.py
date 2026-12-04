"""Record a test's pin activity as a VCD for outside decoders (sigrok).

Enabled by setting PLUMB_CAPTURE_DIR. Each test then writes <dir>/<test_name>.vcd with one
sample per chip clock cycle at 50 MHz (20 ns), the chip's design clock, whatever clock the
simulation itself uses.

Signals, one bit each:
  ui<k>     dedicated inputs ui_in[k]
  uo<k>     dedicated outputs uo_out[k]
  uio<k>    the level on bidirectional pad k: uio_out[k] while the chip drives it
            (uio_oe[k] = 1), otherwise uio_in[k], the level the test's far-end model or
            pull-up puts on the pad. For open-drain buses (I2C, 1-Wire, CAN) the chip pulls low
            by enabling the driver with uio_out = 0, so this is the wired bus level when the
            test models the far end on uio_in.
  uioout<k>, uiooe<k>, uioin<k>   the raw pad signals, for checks that derive their own view
            (for example an open-drain line with a pull-up and no far end modelled).
"""
from __future__ import annotations

import inspect
import os
from pathlib import Path
from typing import List, Tuple

CYCLE_NS = 20


def capture_dir() -> Path | None:
    d = os.environ.get("PLUMB_CAPTURE_DIR")
    return Path(d) if d else None


def current_test_name() -> str:
    for fr in inspect.stack():
        if fr.function.startswith("test_"):
            return fr.function
    return "unknown"


def _bits(v: int) -> List[int]:
    return [(v >> k) & 1 for k in range(8)]


def write_vcd(path: Path, samples: List[Tuple[int, int, int, int, int]]) -> None:
    """samples: (ui_in, uio_in, uo_out, uio_out, uio_oe) per cycle."""
    groups = ["ui", "uo", "uio", "uioout", "uiooe", "uioin"]
    names = [f"{g}{k}" for g in groups for k in range(8)]
    ids = [chr(33 + i) for i in range(len(names))]
    rows = []
    for ui, uio_in, uo, uio_out, uio_oe in samples:
        bus = [(o if e else i) for o, e, i in zip(_bits(uio_out), _bits(uio_oe), _bits(uio_in))]
        rows.append(_bits(ui) + _bits(uo) + bus + _bits(uio_out) + _bits(uio_oe) + _bits(uio_in))
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w") as f:
        f.write("$timescale 1 ns $end\n$scope module plumb $end\n")
        for n, i in zip(names, ids):
            f.write(f"$var wire 1 {i} {n} $end\n")
        f.write("$upscope $end\n$enddefinitions $end\n")
        prev = None
        for t, row in enumerate(rows):
            changes = [f"{b}{i}" for b, i, p in zip(row, ids, prev or [None] * len(row)) if b != p]
            if changes:
                f.write(f"#{t * CYCLE_NS}\n" + "\n".join(changes) + "\n")
            prev = row
        f.write(f"#{len(rows) * CYCLE_NS}\n")
