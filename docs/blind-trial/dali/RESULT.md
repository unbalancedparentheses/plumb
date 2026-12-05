# Blind trial, dali: judge's result

Judge run on 2026-12-04, branch `blind/dali-judge` = `origin/main` (`e42b05f`) + `origin/blind/dali`
(`d477b7b`, PR #44) + `origin/blind/dali-checker` (`3956253`, PR #50), merged without conflicts.
`src/` and `lean/` are identical to main's (`git diff --stat origin/main HEAD -- src lean` is empty).
The firmware is the implementer's `firmware/programs/blind_dali.pasm`, unmodified, 64/64 words, sha256
`b2119f9e3078996eeb4c53ca5fec5d33bf03596e63b68a1f0f3ba214ac5905fa`; it is already in place after the
merge, so the README's copy step is a no-op. Toolchain: `nix develop` (Verilator 5.054, Yosys 0.71,
cocotb 2.1.0), `plumb-golden` built with `nix develop -c lake build plumb-golden` before the
runs; the checker's test asserts the binary exists and compares every simulated cycle with it.
All heavy commands ran under `nice -n 15`, `MAKEFLAGS=-j4`, `LEAN_NUM_THREADS=4`, at most two
simulations at a time.

## Outcome: subset (single-master DALI application controller)

| Criterion | Result |
| --- | --- |
| 1. RTL, Verilator, Lean lockstep | **PASS**: `TESTS=3 PASS=3 FAIL=0`, no violation except the one the abort test provokes on purpose (cycle 358660, listed as expected), 0 warnings, 39,940,737 cycles all compared with Lean, no divergence. No harness fix. |
| 2. Gate level | **PASS**, all three tests, on the Yosys gate netlist synthesized from current `src/` (Verilator, random power-up state, Lean lockstep on): `TESTS=3 PASS=3 FAIL=0`, 0 violations beyond the abort test's expected one. Pin captures byte-identical to RTL. The routed netlist does not match current `src/` and was not simulated. |
| 3. Outside decoder (`sigrok-cli -P dali`, pinned decoder) | **PASS** for every 16-bit forward frame (address and opcode) and every backward frame; corrupted backward frames are not decoded as replies; all four negative controls (one flipped bit, forward or backward frame) decode differently. The pinned decoder cannot decode 24-bit frames at all (see below). |

Wall time: implementer **1 h 16 min** of the 4 h limit (NOTES.md). Judge's runs: RTL 15 min 22 s,
gate level 1 h 07 min (in parallel), sigrok about 15 s per capture set.

All three criteria pass on a stated, documented subset, so the outcome is **subset**:

- **The subset:** a single-master control device (application controller) per IEC 62386-101:
  16-bit forward frames (and 24-bit frames for polling input devices), 8-bit backward frames
  with answer / no answer / corrupted-answer (framing error, collision) reported to the host,
  send-twice within 100 ms (two host transactions), abort of a forward frame when the host
  does not supply a byte. One open-drain pad, `uio[0]`, lane 2 alone (the shared codec is used).
- **Not covered:** multi-master operation: no collision detection while transmitting, no
  priorities / multi-master settling, no multi-master transmitter timing. Plumb therefore cannot
  share a bus with another application controller or with DALI-2 input devices that send events.
  The checker judged single-master to be a legitimate subset of IEC 62386-101 for an application
  controller (CHECKER_NOTES.md, "Is the subset legitimate?"); the implementer declared the same
  limit (NOTES.md, "Limits") but called its outcome "full (single-master control device)". Under
  RULES.md ("full" = the full role) the judge records it as **subset**.
- Other stated limits: the host cannot poll during a transaction (it waits a fixed worst case:
  48.2 ms for 16 bits, 54.8 ms for 24 bits), no glitch filter on the backward frame, frames are
  whole bytes (no 25/32-bit eDALI frames), the stop bit's release comes 80 ns early.

## 1. RTL (Verilator, Lean lockstep): PASS

```
nix develop -c lake build plumb-golden
nice -n 15 nix develop -c make -C docs/blind-trial/checkers/dali selftest      # 12 passed in 4.26 s
PLUMB_CAPTURE_DIR=$PWD/build/captures_rtl MAKEFLAGS=-j4 LEAN_NUM_THREADS=4 \
  nice -n 15 nix develop -c make -C docs/blind-trial/checkers/dali
```

Defaults: `DALI_N=12`, `DALI_SEED=2026`, all answer kinds, lockstep on. Wall: 23:28:31 to 23:43:53 UTC
(15 min 22 s including the Verilator build), with the gate-level run in parallel.

```
T00: FF 8fbe [group 7 QUERY SCENE LEVEL 14] ... answer valid 0xfb settle 5500 us x0.900 -> status 0x0a data 0xfb
T01: FF 151e [short 10 GO TO SCENE 14] ... answer valid 0xe6 settle 10500 us x1.100 -> status 0x0a data 0xe6
T02: FF fba06b [reserved 0xfb command (103)] ... answer none -> status 0x09 data 0x00
T03: FF ff6f [broadcast ADD TO GROUP 15] ... answer corrupt_spec settle 5500 us -> status 0x0e data 0x04
T04: FF ff76 [broadcast REMOVE FROM GROUP 6] ... answer valid 0xba settle 10500 us x0.900 -> status 0x0a data 0xba
T05: FF d82ecc [reserved 0xd8 event (103)] ... answer valid 0xff settle 5500 us x1.100 -> status 0x0a data 0xff
T06: FF c5cb [ DTR2] ... answer corrupt_short x1.100 -> status 0x0e data 0xc2
T07: FF f50c [reserved 0xf5 0x0c] ... answer corrupt_long x0.900 -> status 0x0e data 0x72
T08: FF 1934db [device short 12 command (103)] ... answer corrupt_timing -> status 0x0e data 0x00
T09: FF e9f0 [reserved 0xe9 0xf0] ... answer valid 0x80 settle 6645 us x1.077 -> status 0x0a data 0x80
T10: FF c5cd [ DTR2] ... answer corrupt_spec settle 7038 us x1.060 -> status 0x0e data 0x03
T11: FF eafab8 [reserved 0xea event (103)] ... answer valid 0x66 settle 6845 us x0.907 -> status 0x0a data 0x66
30290211 cycles (605.8 ms of bus time, 9817 stepped singly), 30290211 checked against Lean, 0 errors, 0 warnings, 676 s wall
twice0: FF ff20 [broadcast RESET] ... answer none -> status 0x09 data 0x00
twice1: FF ff20 [broadcast RESET] ... answer none -> status 0x09 data 0x00
send twice: second frame starts 34043 us after the first ends
4825295 cycles (96.5 ms of bus time, 5038 stepped singly), 4825295 checked against Lean, 0 errors, 0 warnings, 111 s wall
gear: [error] cycle 358660: frame-size: 8 data bits (forward frames are 16 or 24)     <- expected, see below
aborted frame: status 0x01
truncated frame as the gear saw it: valid=False bits=[1, 1, 1, 1, 1, 1, 1, 1] halves=['417', ... (17 x 417 us)]
after: FF ff91 [broadcast QUERY CONTROL GEAR PRESENT] ... answer valid 0x5a settle 7000 us x1.000 -> status 0x0a data 0x5a
expected violation: [error] cycle 358660: frame-size: 8 data bits (forward frames are 16 or 24)
4825231 cycles (96.5 ms of bus time, 4970 stepped singly), 4825231 checked against Lean, 0 errors, 0 warnings, 105 s wall
** test_blind_dali_checker.test_dali_random                PASS   605804201.00   675.54 **
** test_blind_dali_checker.test_dali_send_twice            PASS    96505901.00   110.73 **
** test_blind_dali_checker.test_dali_missing_byte_aborts   PASS    96504621.00   104.81 **
** TESTS=3 PASS=3 FAIL=0 SKIP=0                                   798814723.00   891.08 **
```

**Violations, with cycles:** one, and it is the one the abort test provokes on purpose:
`cycle 358660: frame-size: 8 data bits` in `test_dali_missing_byte_aborts` (C = 2 with one byte
pushed; the firmware sent the start bit and the 8 bits of `0xFF`, then released the bus and reported
status `0x01`). The test lists it as expected and does not count it. No other violation and no warning
in any test: every forward-frame phase measured 416.58 us (half bit) to 833.32 us (double half bit),
inside the transmitter windows 366.7..466.7 / 733.3..933.3 us;
Manchester coding, start bit, frame size, stop condition, forward-to-forward and backward-to-forward
settling, no collision with the gear's answer, and the pin rules (only `uio[0]`, only pulled low)
were all clean on all 39,940,737 cycles. The 24-bit frames (T02, T05, T08, T11) decoded at the gear
to exactly the pushed bytes.

The implementer's own tests (`test/test_blind_dali.py`) were not rerun by the judge; the criterion is
the checker's test.

## 2. Gate level

### Netlist provenance

- **Routed netlist: does not match current `src/`.** The only routed netlist published is the
  Tiny Tapeout CI release `layout-cb02e83` (`gh release list`: "Routed layout (Tiny Tapeout CI,
  cb02e83)"). `src/` has changed since: `6a10754` (10BASE-T TX serializer, 2026-12-04 18:03 -0300) and
  `dc81418` (tree muxes for the pin crossbar and lane opcode select, the chip shrink of PR #34,
  2026-12-04 19:54 -0300). The `gds` workflow for later main commits was still `queued` when this was
  judged. `test/gate_level_netlist.v` does not exist and `PDK_ROOT` is not set, so the checker's own
  `make GATES=yes` (Icarus, IHP cells) could not run.
- **Netlist used:** `build/yosys/tt_um_plumb_gates.v`, generated exactly as step [1/6] of
  `test/run_yosys_checks.sh` (the netlist `test/Makefile.gate` reads), from this branch's `src/`
  (identical to `origin/main` `e42b05f`, i.e. after `dc81418`):

  ```
  nice -n 15 nix develop -c yosys -p "read_verilog -sv src/PlumbPinXbar.sv src/PlumbEventXbar.sv \
    src/PlumbCodecStep.sv src/PlumbRxFifo.sv src/PlumbEthTxStep.sv src/PlumbLaneStep.sv \
    src/PlumbCore.sv src/tt_um_plumb.sv; hierarchy -check -top tt_um_plumb; \
    synth -top tt_um_plumb; stat -top tt_um_plumb; write_verilog -noattr build/yosys/tt_um_plumb_gates.v"
  ```

  Yosys 0.71; 26,953 cells (generic Yosys cells from `simcells.v`); sha256
  `f96034c2e4945aa1d0ec2289689ab37241c6c15af35a1ae091bd65e80f112a56`. Simulated with Verilator 5.054
  and `--x-initial unique --x-assign unique` (random power-up flop state), as `test/Makefile.gate`.
  This is a synthesized gate netlist, not the IHP-mapped, placed and routed one.

### Run: PASS (all three tests)

```
PLUMB_CAPTURE_DIR=$PWD/build/captures_gate MAKEFLAGS=-j4 LEAN_NUM_THREADS=4 \
  nice -n 15 nix develop -c make -C docs/blind-trial/checkers/dali -f ../../dali/judge_gate.mk
```

```
30290211 cycles (605.8 ms of bus time, 9817 stepped singly), 30290211 checked against Lean, 0 errors, 0 warnings, 3011 s wall
test_blind_dali_checker.test_dali_random passed
send twice: second frame starts 34043 us after the first ends
4825295 cycles (96.5 ms of bus time, 5038 stepped singly), 4825295 checked against Lean, 0 errors, 0 warnings, 471 s wall
test_blind_dali_checker.test_dali_send_twice passed
gear: [error] cycle 358660: frame-size: 8 data bits (forward frames are 16 or 24)     <- the abort test's expected violation
aborted frame: status 0x01
4825231 cycles (96.5 ms of bus time, 4970 stepped singly), 4825231 checked against Lean, 0 errors, 0 warnings, 471 s wall
test_blind_dali_checker.test_dali_missing_byte_aborts passed
** TESTS=3 PASS=3 FAIL=0 SKIP=0     798814723.00 ns sim   3952.94 s **
```

Wall: 23:28:41 to 00:35:29 UTC (1 h 07 min including the Verilator build; the first 15 min shared
the machine with the RTL run). Every transaction line (frame, decode, answer, status, data) is
identical to the RTL run's (`diff` of the `Tnn:`/`twiceN:`/`after:` lines), and the three gate-level
pin captures are **byte-identical** to the RTL captures (`cmp`), so the sigrok results below hold
for the gate-level run too.

## 3. Outside decoder (sigrok `dali`): PASS (16-bit frames and all backward frames)

- `sigrok-cli` 0.8.0 (`nix shell nixpkgs#sigrok-cli`), libsigrokdecode store path
  `libsigrokdecode-0.5.3-unstable-2024-10-01`. Its `decoders/` tree is identical to libsigrokdecode
  commit `71f451443029322d57376214c330b518efd84f88` (`diff -r` against a fetch of that commit; the only
  difference is the non-Python `edid/config` file). So the decoder used **is** the pinned one.
- Capture: the checker test's own `PLUMB_CAPTURE_DIR` VCDs (same signals as `test/pin_capture.py`),
  from the RTL run above, one file per test.
- Script: `docs/blind-trial/dali/judge_sigrok_dali.py` (added by the judge), following
  `scripts/sigrok_check.py`: only `ui7 = 0` stretches (each holds one whole transaction: the forward
  frame and the backward-frame window), one sample per chip cycle, `-I vcd:downsample=20` (50 MHz).
  The channel is the **wired-AND** level of `uio[0]`: low while the chip pulls it
  (`uio_oe[0] = 1`, `uio_out[0] = 0`) or while the far end pulls it (the checker's gear, on
  `uio_in[0]`). Decoder options: default (`polarity=active-low`, idle high). The waveform is not
  altered. The expected frames come from the test log (bytes pushed, the gear's answer plan).

```
nice -n 15 nix shell nixpkgs#sigrok-cli -c python3 -I docs/blind-trial/dali/judge_sigrok_dali.py \
  build/captures_rtl build/logs/rtl.log
```

What the decoder reports (`Raw data`/`Reply` are the decoder's raw-data row; the fields row in
brackets):

| Transaction | Sent / answered | Decoded | |
| --- | --- | --- | --- |
| T00 | `8F BE`, reply `FB` (x0.9, 5.5 ms) | `Raw data: 8F`, `Raw data: BE`, `Reply: FB` [Group address: 7, Command: 190 (Query Scene 14 Level), Reply: 251] | match |
| T01 | `15 1E`, reply `E6` (x1.1, 10.5 ms) | `15`, `1E`, `Reply: E6` [Short address: 10, Command: 30 (Recall Scene 14)] | match |
| T02 | 24-bit `FB A0 6B`, no answer | nothing | see note |
| T03 | `FF 6F`, corrupted answer (101 9.5.2) | `FF`, `6F`, no reply [BROADCAST, Command: 111 (Add to Group 15)] | match |
| T04 | `FF 76`, reply `BA` (x0.9, 10.5 ms) | `FF`, `76`, `Reply: BA` [BROADCAST, Command: 118 (Remove from Group 6)] | match |
| T05 | 24-bit `D8 2E CC`, reply `FF` | `Reply: FF` only | see note |
| T06 | `C5 CB`, 7-bit answer | `C5`, `CB`, no reply [Extended Command: C5 (DTR2 = DATA), Data: 203] | match |
| T07 | `F5 0C`, 9-bit answer | `F5`, `0C`, no reply | match |
| T08 | 24-bit `19 34 DB`, stretched-start answer | nothing | see note |
| T09 | `E9 F0`, reply `80` | `E9`, `F0`, `Reply: 80` | match |
| T10 | `C5 CD`, corrupted answer | `C5`, `CD`, no reply [DTR2 = DATA, Data: 205] | match |
| T11 | 24-bit `EA FA B8`, reply `66` | `Reply: 66` only | see note |
| twice0/1 | `FF 20` twice, no answer | `FF`, `20` each [BROADCAST, Command: 32 (Reset)] | match |
| abort | C = 2, only `FF` pushed | `Reply: FF` | see note |
| after | `FF 91`, reply `5A` | `FF`, `91`, `Reply: 5A` [BROADCAST, Command: 145 (Query Ballast)] | match |

Result: every 16-bit forward frame (11 of them) decodes to the address and opcode bytes pushed, and
every valid backward frame (7, half bits x0.9 to x1.1, settling 5.5 to 10.5 ms) decodes to the gear's
byte. None of the four corrupted-answer kinds is decoded as a reply. Script result: `ALL MATCH: True`.
Full output: `build/logs/sigrok_rtl.txt` (not committed; rerun the command).

Notes:
- **24-bit frames are not decodable by the pinned decoder.** `decoders/dali/pd.py` calls
  `handle_bits` only for 17 bits (forward) or 9 bits (backward) and silently drops any other length;
  a 25-bit frame gives no annotation, Plumb's or anyone's. The 24-bit frames are therefore checked
  only by the checker's gear (criterion 1, where they decode exactly), not by the oracle. Their
  backward frames are decoded.
- **The abort transaction** (start bit + `0xFF`, then released) is decoded as `Reply: FF`: the
  pinned decoder tells forward from backward by length only, and a truncated 8-bit forward frame has
  a backward frame's length. That is what the wire carries (the gear rejected it, criterion 1); it is
  recorded, not counted against the firmware.

### Negative controls: PASS

One Manchester bit cell swapped (its two halves exchanged, so one bit flips and the coding stays
valid), on the decoded waveform only:

| Where | Decoded |
| --- | --- |
| T00 forward frame, address byte bit 4 (`8F` -> `9F`) | `Raw data: 9F`, `BE`, `Reply: FB`: decoded differently |
| T00 backward frame (gear half bit 18,750 cycles), data bit 3 (`FB` -> `DB`) | `Reply: DB`: decoded differently |
| `after` forward frame, address byte bit 4 (`FF` -> `EF`) | `Raw data: EF`, `91`, `Reply: 5A`: decoded differently |
| `after` backward frame, data bit 3 (`5A` -> `7A`) | `Reply: 7A`: decoded differently |

The same script on the gate-level captures (`build/captures_gate`) gives the same output line for
line (only the file names differ) and `ALL MATCH: True`.

## Implementer

- Wall time (NOTES.md): start 2026-12-04 21:01:23 UTC, end 22:17:02 UTC, **1 h 16 min** of the 4 h
  limit (about 45 min of it waiting for simulations on a shared machine).
- Program: lane 2, `blind_dali.pasm`, 64/64 words.
- Self-declared outcome: "full (single-master control device)"; multi-master listed as not done.
- The implementer ran neither sigrok nor gate level (kept blind, as the rules intend).

### Documentation gaps the implementer listed (NOTES.md, condensed)

1. Assembler syntax is undocumented: mnemonics (`JC`, `HOST_RX`, `WAITPIN_FALL`, `CODEC_NRZI_DEC`,
   ...), `OUTBIT`/`INBIT` operand order, and `.equ NAME VALUE` (a comma becomes part of the name)
   are only in `plumb_asm.py` and the examples.
2. `HOST_RX` on an empty FIFO is not specified (the register is still overwritten), nor that a valid
   read pops the FIFO.
3. The host cannot see `hostTxVld`: readback shows only the 8-bit `hostTx`; every program must invent
   a handshake (here: a busy code plus a host "fetch" byte).
4. Reading back needs configuration mode, which pauses all lanes and releases every `uio` pad; so a
   host cannot poll during a timed transaction. The pad release is only in WRITEUP.md and SIGROK.md.
5. Codec arbitration: ISA.md does not say what the losing lane gets; in the Lean model it silently
   receives the winner's result and its own command is dropped.
6. No call/return: "common protocols fit comfortably within 64 instructions" hides that every delay
   must be inlined; DALI needed all 64 words.
7. `SHLC`/`SHRC` wording does not say whether the old or new carry is shifted in.
8. The `JMP` row of the ISA opcode table contains a leftover editing note.
9. Numbers disagree between documents (87 vs 50 theorems, 21 vs 22 cocotb tests; "24 digital pins"
   in info.md vs 16 in / 16 out in ARCHITECTURE.md).
10. How to add or run a separate cocotb test module is not documented
    (`COCOTB_TEST_MODULES=...` works).
11. `DJNZ` with a zero register loops 256 times (derivable, but delay loops depend on it).

## Checker's eight ambiguities (CHECKER_NOTES.md, A1-A8, condensed)

1. **A1 Transmitter versus receiver windows.** The gear holds the control device to the stricter
   single-master transmitter window (half bit 366.7..466.7 us), not the receiver's 333.3..500 us.
   Plumb's 416.66 us is well inside.
2. **A2 Where "end of the forward frame" is** for the 5.5..10.5 ms settling: last edge plus one Te
   for a final '1', last edge for a final '0' (S2 measures "from the start of stop condition
   measurement"; INTERFACE.md from the end of the last bit). The readings differ by at most 0.42 ms;
   the gear's answers stay inside the window under its own, stricter reading.
3. **A3 Settling before a forward frame that follows a backward frame:** S4 gives >= 2.4 ms, S2's
   single-master table 13.5 ms (to 75 ms) between forward frames. Under 2.4 ms is an error,
   2.4..13.5 ms a warning; forward-to-forward >= 13.5 ms is an error. (No warning occurred.)
4. **A4 Corrupted backward frame:** the spec's (1.3..2.0 ms active after a possibly valid start), plus
   wrong size and bit-timing violations; all four are expected as status 0x0E, which DALI treats as
   "an answer was received".
5. **A5 Backward frames outside 5.5..10.5 ms** are not tested: INTERFACE.md listens 12.5 ms, and the
   spec does not say what the control device must report for them.
6. **A6 Frame sizes other than 16/24:** INTERFACE.md allows C = 1..8; only C = 2 and 3 are tested.
7. **A7 Transaction time:** INTERFACE.md quotes 2,740,000 cycles for C = 3, its own formula gives
   2,741,650; the test waits the formula's value rounded up to 10,000 cycles (2,410,000 / 2,750,000)
   and does not try to detect an earlier end.
8. **A8 Send-twice measurement:** the 100 ms limit is measured from the end of the first frame to the
   start of the second (S2 Table 24). Measured: 34.0 ms.

## Judge's notes

- Files added by the judge: this file, `docs/blind-trial/dali/judge_sigrok_dali.py` (sigrok check),
  and `docs/blind-trial/dali/judge_gate.mk` (gate-level harness, below). **No change** to the
  implementer's firmware or to the checker's model, test, plans or Makefile; no fix was needed for
  criterion 1.
- `judge_gate.mk` is an integration harness, not a fix: it points the checker's unmodified test module
  at the Yosys gate netlist with Verilator, the way `test/Makefile.gate` does for the main suite,
  because the checker's own `GATES=yes` target needs `test/gate_level_netlist.v` (a routed netlist)
  and `PDK_ROOT`, neither of which exists for current `src/`. Verbatim:

  ```make
  SIM ?= verilator
  TOPLEVEL_LANG ?= verilog
  REPO := $(abspath $(CURDIR)/../../../..)
  YOSYS_DATDIR := $(shell yosys-config --datdir)
  VERILOG_SOURCES += $(YOSYS_DATDIR)/simcells.v
  VERILOG_SOURCES += $(REPO)/build/yosys/tt_um_plumb_gates.v
  TOPLEVEL = tt_um_plumb
  COCOTB_TEST_MODULES = test_blind_dali_checker
  SIM_BUILD = sim_build/gate_yosys_verilator
  EXTRA_ARGS += --x-initial unique --x-assign unique -Wno-DECLFILENAME -Wno-UNUSEDSIGNAL \
  	-Wno-UNOPTFLAT -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-TIMESCALEMOD
  include $(shell cocotb-config --makefiles)/Makefile.sim
  ```

  Could it hide a failure? It changes only which model of the chip is simulated; the test, the gear,
  the Lean comparison and every check are the same code. It cannot make a failing check pass. What it
  cannot show is anything the generic Yosys netlist does not model (IHP cell mapping, placement,
  routing, timing).
- The sigrok script decodes the capture as recorded; it does not change the waveform except in the
  negative controls, which are reported separately.
- Build products (`build/`, `sim_build/`) and full logs are not committed; the commands above
  regenerate them.
