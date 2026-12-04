"""Judge's pin capture for the cec blind trial (not part of the firmware or the checker).

Re-exports the checker's four cocotb tests unchanged and records, run-length, what the bench
already computes every observed cycle: ui_in[7], the wired-AND CEC line (Plumb's pull-down OR the
checker's follower OR a second initiator), and Plumb's own uio_oe[0] / uio_out[0]. Nothing in the
checker's model, bench, stimulus or checks is replaced: `_observe`, `tick` and `close` are wrapped,
the originals run first and their results are returned unchanged.

  JUDGE_CAPTURE_DIR=<dir>  ->  <dir>/<test_name>.rle, one line per change:
                               "<cycle> <ui7> <line> <oe0> <out0>"

Run as COCOTB_TEST_MODULES=judge_cec_capture with PYTHONPATH containing both
docs/blind-trial/checkers/cec and docs/blind-trial/cec.
"""
from __future__ import annotations

import os
from pathlib import Path

import test_blind_cec_checker as T
from test_blind_cec_checker import (  # noqa: F401  (re-exported so cocotb discovers them)
    test_cec_a_directed_and_broadcast, test_cec_b_streamed_16_blocks,
    test_cec_c_streamed_nack_and_reject, test_cec_d_arbitration,
)

_DIR = os.environ.get("JUDGE_CAPTURE_DIR")
_orig_observe = T.CecBench._observe
_orig_tick = T.CecBench.tick
_orig_close = T.CecBench.close


def _observe(self, c, out):
    r = _orig_observe(self, c, out)
    _, uio_out, uio_oe = out
    row = ((getattr(self, "_judge_ui", 0) >> 7) & 1, self.line, uio_oe & 1, uio_out & 1)
    rec = self.__dict__.setdefault("_judge_rec", [])
    if not rec or rec[-1][1] != row:
        rec.append((c, row))
    self._judge_last = c
    return r


async def tick(self, ui=0x00, rst=1):
    self._judge_ui = ui
    try:
        return await _orig_tick(self, ui, rst)
    finally:
        self._judge_ui = 0     # run_const (fast-forward) only runs with ui_in = 0


async def close(self, ok):
    try:
        return await _orig_close(self, ok)
    finally:
        if _DIR:
            name = _test_name()
            p = Path(_DIR) / f"{name}.rle"
            p.parent.mkdir(parents=True, exist_ok=True)
            with p.open("w") as f:
                for c, row in self.__dict__.get("_judge_rec", []):
                    f.write(f"{c} {' '.join(map(str, row))}\n")
                f.write(f"{self.sim.cycle} end\n")


def _test_name() -> str:
    import inspect
    for fr in inspect.stack():
        if fr.function.startswith("test_cec_"):
            return fr.function
    return os.environ.get("COCOTB_TEST_FILTER", "unknown")


T.CecBench._observe = _observe
T.CecBench.tick = tick
T.CecBench.close = close
