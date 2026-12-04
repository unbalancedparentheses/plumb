# Blind trial: HDMI CEC, checker

Independent far end for the implementer's CEC initiator (`firmware/programs/blind_cec.pasm`,
lane 2, open-drain `uio[0]`, as described in the implementer's `INTERFACE.md`). Written from the
CEC specification without seeing the firmware, its notes or its tests.

| File | What |
| --- | --- |
| `cec_model.py` | The model: `CecChecker` (follower + monitor of the chip's own pull-down), `CecInitiator` (reference / competing initiator), `run_bus` (event-driven wired-AND bus for the self-test) |
| `selftest_cec_model.py` | Self-test of the model against the reference initiator: clean frames and 15 planted faults |
| `test_blind_cec_checker.py` | cocotb test of the chip, Verilator RTL in lockstep with the Lean golden model |
| `lockstep_feeder.py` | Helper process: feeds `plumb-golden` every cycle and compares its outputs with the RTL's (run-length records from the test) |
| `CHECKER_NOTES.md` | Rules checked, spec references, whether the subset is legitimate, ambiguities |

## Self-test (no simulator)

```sh
python3 -I docs/blind-trial/checkers/cec/selftest_cec_model.py
```

28 checks, well under a second.

## Running the chip test

The program is loaded at run time and is not on this branch. Once the implementer has finished,
from the repository root:

```sh
git show origin/blind/cec:firmware/programs/blind_cec.pasm > firmware/programs/blind_cec.pasm
nix develop -c lake build plumb-golden            # the Lean golden model, if not built yet
nix develop -c make -C test SIM=verilator \
    COCOTB_TEST_MODULES=test_blind_cec_checker \
    PYTHONPATH=$PWD/docs/blind-trial/checkers/cec
```

One test only: add `COCOTB_TEST_FILTER=test_cec_d_arbitration` (or `_a_`, `_b_`, `_c_`).
Gate level: the same command with `GATES=yes` once `test/gate_level_netlist.v` is in place
(the test touches only the top-level ports).

The Lean lockstep is on by default and the test fails if `plumb-golden` is missing.
`CEC_GOLDEN=0` turns it off for quick iteration only; such a run is not a pass.
`CEC_PROGRAM=/path/to/file.pasm` loads another program.

## Harness probe (no implementer firmware needed)

`probe/harness_probe.pasm` is a throwaway program written by the checker, **not** a CEC
implementation: on any host byte it waits 17.5 ms and sends the fixed frame `FF` (start bit plus
ten logical 1s). `probe/test_cec_harness_probe.py` runs it through the same bench: a clean
frame passes; against a second initiator sending `30` the probe keeps transmitting after losing
the first bit, and the bench must report `dut.must_stop` at the cycle of each extra bit and the
status mismatch; a third frame then passes. It checks the fast-forward, the lockstep feeder and
the bus wiring on the real RTL.

```sh
nix develop -c make -C test SIM=verilator COCOTB_TEST_MODULES=test_cec_harness_probe \
    PYTHONPATH=$PWD/docs/blind-trial/checkers/cec:$PWD/docs/blind-trial/checkers/cec/probe \
    CEC_PROGRAM=$PWD/docs/blind-trial/checkers/cec/probe/harness_probe.pasm
```

Result on this branch: pass, 7,323,590 cycles bit-exact against Lean, about 6 minutes.

## Run time

CEC is slow: a data bit is 2.4 ms = 120,000 cycles, a 16-block frame about 19 M cycles, and the
chip waits 17 ms (850 k cycles) before every frame. The four tests simulate about 65 M chip
cycles in all (a: ~22 M, b: ~21 M, c: ~14 M, d: ~10 M).

The RTL is fast-forwarded while no device changes its pull-down (it wakes on any change of
`uo_out`, `uio_out` or `uio_oe`), so Python does almost no per-cycle work; the limit is Verilator
itself driven by cocotb's clock. Measured on the development machine (32 cores, but a load
average of ~68 from other jobs): Verilator ~25 k cycles/s, both for a bare `ClockCycles` and
for this test's fast-forward, and the Lean golden model, which runs in its own process
(`lockstep_feeder.py`) and checks every cycle, keeps up within about two minutes. That is about
**45 minutes** for all four tests under that load, plus the Verilator build; an idle machine
should be faster. The tests are independent; to run them in parallel give each its own build
directory, e.g. `SIM_BUILD=sim_build/cec_b COCOTB_TEST_FILTER=test_cec_b_streamed_16_blocks`.

The log prints, per message, the cycle range, the fast-forwarded cycles and the wall time, and
at the end of each test the number of cycles compared with Lean.

## What the test sends

| Test | Messages | Expected status |
| --- | --- | --- |
| `test_cec_a_directed_and_broadcast` | directed poll `40`; directed `40 44 41 05`; broadcast `4F 36`; directed `40 8F` NACKed on block 1; `48 46 47` to an absent device (header NACK); broadcast poll `4F` rejected | 04, 04, 04, 09, 03, 09 |
| `test_cec_b_streamed_16_blocks` | directed 16 blocks, bytes 4..15 streamed live | 04 |
| `test_cec_c_streamed_nack_and_reject` | directed 6 blocks NACKed on block 4; broadcast 5 blocks rejected on block 2; broadcast 5 blocks accepted (all streamed) | 03, 03, 04 |
| `test_cec_d_arbitration` | `40 04` against a second initiator sending `30` (Plumb loses on the second address bit); retry of `40 04`; `40 9F` against a second initiator sending `50 00` (Plumb wins on the fourth) | 01, 04, 04 |

For every message: no rule violation on the wire, the bits Plumb sends equal the message with
EOM only on the last block and ACK sent as 1, Plumb stops exactly where it must, the follower
decodes the expected bytes from the line, and the status the program reports equals both the
test's expectation and the status the checker derives from the wire alone.
