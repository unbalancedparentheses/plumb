# DALI checker (blind trial)

An independent DALI control-gear model and a cocotb test for the implementer's DALI control
device program on Plumb. `CHECKER_NOTES.md` lists the rules checked, the sources and the
ambiguities.

| File | What |
| --- | --- |
| `dali_gear.py` | Control-gear model on the wired-AND bus: checks forward frames, decodes address/opcode, answers / does not answer / answers corrupted, reports violations by cycle |
| `dali_ref.py` | Pure-Python reference control device, used only to self-test the gear |
| `test_dali_gear_selftest.py` | Self-test: gear against the reference (no simulator) |
| `test_blind_dali_checker.py` | cocotb test: Plumb RTL + Lean lockstep + gear model |
| `Makefile` | cocotb runner (Verilator by default; `GATES=yes` for the routed netlist) |

## Run

The implementer's program is not on this branch. Copy it in first:

```sh
# from the repository root
cp <implementer branch>/firmware/programs/blind_dali.pasm firmware/programs/
nix develop -c lake build plumb-golden          # Lean model for the lockstep, once

# self-test of the gear model (about 10 s)
nix develop -c make -C docs/blind-trial/checkers/dali selftest

# the checker test on the RTL, in lockstep with Lean
nix develop -c make -C docs/blind-trial/checkers/dali
```

Useful variables: `DALI_N` (random transactions, default 12), `DALI_SEED`, `DALI_KINDS`
(for example `valid,none`), `DALI_PASM` (another program file), `DALI_GOLDEN=0` (no Lean
lockstep), `COCOTB_TEST_FILTER=test_dali_random` (one test),
`PLUMB_CAPTURE_DIR=<dir>` (one VCD per test, same signals as `test/pin_capture.py`, for the
sigrok check; `uio0` is the bus).

Gate level: `make GATES=yes` with `test/gate_level_netlist.v` and `PDK_ROOT` set, as in
`test/Makefile`. That runs on Icarus and is far slower than Verilator; use a small `DALI_N`.

## Run time

DALI is slow next to the 50 MHz clock: one transaction is 2.4 to 2.75 million cycles, and
the test steps every cycle through cocotb. Measured on Verilator with the Lean lockstep in
4096-cycle batches: see the numbers in the PR description. The default run (12 random
transactions + send twice + abort, about 43 million cycles) takes about the time stated
there. `DALI_N=6` roughly halves `test_dali_random`.
