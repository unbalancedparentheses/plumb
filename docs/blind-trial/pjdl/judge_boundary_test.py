"""Blind trial, PJDL (judge): the subset boundary for the response timeout.

Not part of the checker's test and not a change to it: it reuses the checker's bench and far end
unchanged (`PjdlBench`, `frame_case` from test_blind_pjdl_checker.py) and only picks frame lengths
the checker's test does not run. INTERFACE.md and CHECKER_NOTES.md say the T byte lets the
program keep the line busy for the full PJDL response timeout (20 us * N + 13 us) only up to
N = 211. This runs a no-answer frame of 211 bytes (must pass) and of 212 bytes (expected to be
reported, as the 255-byte run is).

Run (from the repository root):
  PYTHONPATH=$PWD/docs/blind-trial/checkers/pjdl:$PWD/docs/blind-trial/pjdl \
    nix develop -c make -C test SIM=verilator COCOTB_TEST_MODULES=judge_boundary_test
"""
import random

import cocotb

from test_blind_pjdl_checker import SEED, PjdlBench, frame_case


async def _no_answer(dut, n):
    b = PjdlBench(dut)
    rng = random.Random(SEED ^ n)
    try:
        await b.start()
        await frame_case(b, [rng.randrange(256) for _ in range(n)], None)
        dut._log.info(f"PASS no-answer frame N={n}, {b.h.cycle} cycles")
    finally:
        b.close()


@cocotb.test()
async def judge_no_answer_211(dut):
    await _no_answer(dut, 211)


@cocotb.test()
async def judge_no_answer_212(dut):
    await _no_answer(dut, 212)
