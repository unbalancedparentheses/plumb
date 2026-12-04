# Blind trial: PJDL checker

Independent far end and cocotb test for the PJDL (PJON Padded Jittering Data Link, v5.0, mode 1)
transmitter that the implementer writes as `firmware/programs/blind_pjdl.pasm`. Written from the
public PJDL specification and the implementer's `INTERFACE.md` only, without the firmware.

| File | What it is |
| --- | --- |
| `pjdl_far_end.py` | The far end: a PJDL mode-1 receiver and synchronous responder on the bus `uio[0]` (pull-down modelled), plus the bus monitor (contention, other pads). |
| `test_blind_pjdl_checker.py` | cocotb test: loads the program into lane 2, runs it in lockstep with the Lean model, and drives frames through the far end. |
| `pjdl_ref_tx.py` | Pure-Python PJDL reference transmitter, used only by the self-test. |
| `selftest_pjdl_checker.py` | Self-test of the far end against the reference transmitter: positive cases, and one negative case per rule. |
| `CHECKER_NOTES.md` | The rules checked, the subset, the ambiguities. |

## Run against the implementer's firmware

From the repository root, once the firmware is copied in:

```sh
cp <implementer-branch>/firmware/programs/blind_pjdl.pasm firmware/programs/
nix develop -c lake build plumb-golden          # the Lean model, for the lockstep
PYTHONPATH=$PWD/docs/blind-trial/checkers/pjdl \
  nix develop -c make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_pjdl_checker
```

- Gate level: the same with `-f Makefile.gate` (after `make yosys-sat`), or `GATES=yes` for the
  routed netlist, and the same `COCOTB_TEST_MODULES`.
- One test only: add `COCOTB_TEST_FILTER=test_blind_pjdl_frames` (or `_carrier_sense`,
  `_long_frame`).
- `PJDL_LONG=1` makes the long test use a 255-byte frame (about 6.5 M cycles; slow).
- `PJDL_SEED=<n>` changes the random bytes and lengths; `PJDL_PROGRAM=<file>` loads another file
  from `firmware/programs/`.
- `PLUMB_CAPTURE_DIR=<dir>` writes a VCD per test (pin `uio0` is the bus), for the sigrok check.
- The test fails if `plumb-golden` is not built, so the lockstep cannot be silently off; set
  `PJDL_ALLOW_NO_GOLDEN=1` to run without it.

A failure lists every violation with its cycle number (the harness cycle: the same count as the
lockstep and the VCD).

## Self-test (no simulator)

```sh
python3 docs/blind-trial/checkers/pjdl/selftest_pjdl_checker.py
```

31 cases: 10 positive (nominal, INTERFACE.md timing, slow and fast bits within tolerance, long
pads, preamble, keep-busy variants, foreign traffic before the frame, no response requested),
21 negative, one broken rule each; all must be reported.
