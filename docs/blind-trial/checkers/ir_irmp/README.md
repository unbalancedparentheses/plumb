# ir_irmp checker

Independent receiver side for the blind-trial protocol `ir_irmp` (IR remote control: NEC + repeat,
Samsung32, Sony SIRC 12/15/20, Philips RC-5). Written without seeing the implementer's firmware,
notes or tests; only their `INTERFACE.md` (pins, host bytes, timing summary) and public specs.

| File | What |
| --- | --- |
| `ir_model.py` | Receiver model (demodulated pin + carrier pin) and a pure-Python reference transmitter |
| `selftest_ir_model.py` | Receiver vs reference transmitter: clean sequences and 25 injected faults |
| `dryrun_plan.py` | The cocotb test's host scheduling against a fake transmitter (no chip) |
| `test_blind_ir_irmp_checker.py` | cocotb test on the chip, with batched Lean lockstep |
| `CHECKER_NOTES.md` | Rules, tolerances, sources, and whether the declared subset is legitimate |

## Self-test (no chip, no firmware)

```sh
python3 -I docs/blind-trial/checkers/ir_irmp/selftest_ir_model.py
nix develop -c python3 docs/blind-trial/checkers/ir_irmp/dryrun_plan.py
```

## Running against the implementer's firmware

The test loads `firmware/programs/blind_ir_irmp.pasm` (lane 0) and
`firmware/programs/blind_ir_irmp_mod.pasm` (lane 1) at run time. They are not on this branch;
copy them in from the implementer's branch first:

```sh
git checkout origin/blind/ir_irmp -- firmware/programs/blind_ir_irmp.pasm firmware/programs/blind_ir_irmp_mod.pasm
nix develop -c lake build plumb-golden          # the Lean model for lockstep
PYTHONPATH=$PWD/docs/blind-trial/checkers/ir_irmp \
  nix develop -c make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_ir_irmp_checker \
    SIM_BUILD=sim_build/rtl_verilator_o2 BUILD_ARGS="OPT_FAST=-O2 OPT_SLOW=-O1 OPT_GLOBAL=-O2"
```

The `SIM_BUILD`/`BUILD_ARGS` part is optional: it builds the Verilator model with `-O2` instead of
the default `-Os` (about 4.5 minutes to compile, then 9 instead of 45 µs per simulated cycle).
Without the firmware, the two self-test tests pass and the four protocol tests fail with
"implementer firmware not found"; that is expected on this branch.

One protocol only: add `COCOTB_TEST_FILTER=test_ir_03_sirc` (names: `test_ir_00_receiver_model_selftest`,
`test_ir_00b_batched_harness_selfcheck`, `test_ir_01_nec`, `test_ir_02_samsung32`, `test_ir_03_sirc`,
`test_ir_04_rc5`).

Gate level: the same command with `GATES=yes` (and `SIM=icarus`, as the main suite does for the
netlist), after `test/gate_level_netlist.v` is in place.

Pin captures for sigrok: set `PLUMB_CAPTURE_DIR=/some/dir`; each protocol test writes
`test_blind_ir_irmp_<proto>.vcd` (same signal names as `test/pin_capture.py`, one sample per 20 ns;
`uo4` is the demodulated pin, `uo5` the carrier).

Environment:

- `IR_SEED` (default 2026): the random addresses and commands.
- `IR_LOCKSTEP=0`: skip the Lean comparison (the RTL is then checked by the receiver only).
- `IR_QUICK=1`: one frame per protocol (NEC: a frame and one repeat), for a fast smoke run.

Runtime: about 45 million chip cycles in all (0.9 s of IR time; NEC about 250 ms, Samsung32 200 ms,
SIRC 230 ms, RC-5 250 ms). Verilator runs the idle stretches as single timer waits. `plumb-golden`
runs in parallel, fed from a background thread, and is the slower of the two at about 17 µs per
cycle on the development machine. A full run with lockstep therefore takes roughly 13 minutes with
the `-O2` build. That is about 7 minutes without lockstep, and about 35 minutes with the default
`-Os` build.
