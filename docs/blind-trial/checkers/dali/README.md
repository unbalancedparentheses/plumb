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

DALI is slow next to the 50 MHz clock: one transaction is 2.4 to 2.75 million cycles. Every
cycle is simulated and compared with the Lean model. Stretches where no input changes are
run as one `ClockCycles` wait raced against any output change. The Lean comparison is
batched (up to 50,000 cycles, one batch in flight while the simulator runs), so the cost is
Verilator plus the Lean model, not Python per cycle.

Measured on Verilator 5.054 with the Lean lockstep on (every cycle compared), on
a shared 32-core machine at load average ~60:

| Test | Transactions | Cycles | Wall |
| --- | --: | --: | --: |
| `test_dali_random` (`DALI_N=12`) | 12 | 30.3 M | 18 min |
| `test_dali_send_twice` | 2 | 4.8 M | 2.4 min |
| `test_dali_missing_byte_aborts` | 2 | 4.8 M | 2.5 min |
| total | 16 | 39.9 M | 23 min |

That is about 90 s per transaction under that load; an idle machine should be faster.
`DALI_N=9` still runs every corner case.

These numbers come from a throw-away stand-in program the checker wrote only to exercise the
test (it is not committed and is not the implementer's program). With it, `test_dali_random`
(answer kinds `valid,none`) and `test_dali_send_twice` passed with no violation and no
lockstep divergence. `test_dali_missing_byte_aborts` failed as it should: the stand-in has no
abort handling and sent a stale byte as a valid frame.
