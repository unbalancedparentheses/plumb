# PJDL: judge's result

Protocol `pjdl` (PJON Padded Jittering Data Link), sixth in the draw (`DRAW.md`). Judged against
`RULES.md` as sealed in `3fc703c`.

| | |
| --- | --- |
| Implementer | branch `blind/pjdl` @ `e11b62f`, PR #33: `firmware/programs/blind_pjdl.pasm` (64 words, lane 2), `INTERFACE.md`, `NOTES.md`, own tests `test/test_blind_pjdl.py` |
| Checker | branch `blind/pjdl-checker` @ `6a0a04b`, PR #38: `docs/blind-trial/checkers/pjdl/` (far end, cocotb test, self-test 31/31) |
| Judge branch | `blind/pjdl-judge` = `origin/main` @ `fa2f11b` + merge of both branches, no conflicts. `src/` is unchanged by either branch. (`origin/main` has since moved to `e86a75d`; the difference is Lean proof files only, no change to `src/` or to the Lean model `plumb-golden` runs.) |
| Toolchain | `nix develop`: Verilator 5.054, cocotb 2.1.0, Yosys 0.71+post; `nix shell nixpkgs#sigrok-cli`: sigrok-cli 0.8.0, libsigrokdecode built from `71f451443029322d57376214c330b518efd84f88` (the pinned commit; the nixpkgs derivation's `src.rev`) |

## Outcome: **subset**

All three criteria pass on this subset of PJDL v5.0:

- **Mode 1 only** (110 µs pad, 44 µs bit). Modes 2 to 4 would need other delay constants.
- **Plumb is the transmitter**: carrier sense, 3-pad frame initializer, padded bytes LSB first,
  keep-busy pulses, and reception of the one-byte synchronous response (ACK/NAK or any byte),
  reported in `HOST_TX`. The host builds the PJON packet (id, header, length, CRCs); PJDL is the
  link layer under it.
- **No random back-off.** Carrier sense waits a fixed 545.7 µs of idle line (spec: one byte +
  latency + a small random time). The fixed part meets the spec minimum (checked); two Plumb
  senders that start sensing together would collide every time.
- **The response window covers the PJDL response timeout (20 µs · N + 13 µs) only up to N = 211
  bytes.** The host passes the number of listen windows `T` as one byte, and 255 windows of
  834 cycles fall short of the timeout for N ≥ 212. Confirmed on RTL: the 255-byte no-answer frame
  of `PJDL_LONG=1` is reported (below); a judge-added run with the checker's bench passes at
  N = 211 and is reported at N = 212.
- No extended preamble (optional in the spec; PJON's default). A response byte 0x00 cannot be
  told apart from no response. No time-out inside a response (a far end that stops mid-answer
  hangs the lane until a soft reset). These are reporting/robustness limits, not wire rules.

It is not **full** because of the last two wire-level items (no random back-off, timeout
coverage up to 211 bytes), which the checker asked to be listed and which the 255-byte run shows.

## 1. RTL (Verilator, lockstep with the Lean model)

`plumb-golden` built first (`nix develop -c lake build plumb-golden`); the checker's test refuses
to run without it, and every run logged `Lean lockstep on`.

```sh
PLUMB_CAPTURE_DIR=$PWD/build/judge/captures PYTHONPATH=$PWD/docs/blind-trial/checkers/pjdl \
  nix develop -c make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_pjdl_checker \
  SIM_BUILD=sim_build/judge_rtl_default COCOTB_RESULTS_FILE=$PWD/build/judge/rtl_default.xml
# the same with PJDL_LONG=1 (SIM_BUILD=sim_build/judge_rtl_long, captures_long)
```

**Default run: PASS, 3/3, no violations.**

```
PASS test_blind_pjdl_frames (1783423 cycles, Lean lockstep on)
PASS test_blind_pjdl_carrier_sense: 8 foreign pulses up to cycle 94887; frame started 27304 cycles later (spec minimum 25950); ...
PASS test_blind_pjdl_long_frame: N=40 (timeout 40650 cycles), 2214162 cycles
** TESTS=3 PASS=3 FAIL=0 SKIP=0     43077403.00 ns   753.51 s
```

Frames in the default run (from the log): N = 1, 2, 3 (`00 ff 68`), 11, 1 (`ff`), 13, 7, 2 (T = 0),
2, and 5 (carrier sense), 40 and 40; answers ACK, NAK, 0x81, ACK right after the frame (no
keep-busy pulse), and no answer. Every pad 5500 cycles (5504 when bit 7 = 1 runs into the pad:
the 4-cycle overhead INTERFACE.md states), keep-busy pulses 550 cycles, first pulse 286 to 288
cycles after the frame, HOST_TX as expected in every case.

**`PJDL_LONG=1`: FAIL, 2/3; one violation, the documented subset limit.**

```
frame N=255 33d5fbae5194164f... T=255 answer=0x6 (after pulse 1) -> HOST_TX 0x06; ...      (passes)
AssertionError: PJDL violations (frame 1), 1:
  cycle 13260735: sender stopped keeping the line busy (last activity at cycle 13260735) before
  the response timeout of 20 us * 255 + 13 us (ends at cycle 13304545)
** test_blind_pjdl_frames          PASS
** test_blind_pjdl_carrier_sense   PASS
** test_blind_pjdl_long_frame      FAIL   132657881.00 ns  1983.66 s
** TESTS=3 PASS=2 FAIL=1 SKIP=0
```

The 255-byte frame itself (bytes, pads, ACK, HOST_TX) is correct; the violation is the listening
time after the second, unanswered 255-byte frame: 43,810 cycles (876 µs) short of the timeout.
That is what INTERFACE.md predicts: the last pulse ends at `f + 261 + 834·253 + 575 = f + 211,838`,
the timeout at `f + 255,650`.

**Boundary (judge-added, `docs/blind-trial/pjdl/judge_boundary_test.py`).** It imports the
checker's `PjdlBench` and `frame_case` unchanged and runs one no-answer frame of 211 bytes and one
of 212 (T from the checker's `windows_for`, capped at 255):

```sh
PYTHONPATH=$PWD/docs/blind-trial/checkers/pjdl:$PWD/docs/blind-trial/pjdl \
  nix develop -c make -C test SIM=verilator COCOTB_TEST_MODULES=judge_boundary_test
```

Result: N = 211 **passes**; N = 212 is **reported**, one violation, 812 cycles (16 µs) short,
as INTERFACE.md's T arithmetic predicts:

```
PASS no-answer frame N=211, 5610973 cycles
AssertionError: PJDL violations (frame 0), 1:
  cycle 5631160: sender stopped keeping the line busy (last activity at cycle 5631160) before
  the response timeout of 20 us * 212 + 13 us (ends at cycle 5631972)
** judge_boundary_test.judge_no_answer_211   PASS    56109731.00 ns   683.26 s
** judge_boundary_test.judge_no_answer_212   FAIL    56362131.00 ns   745.30 s
```

So the RTL criterion passes on the subset "frames up to 211 bytes when a synchronous response is
requested". Frames of any length up to 255 are sent correctly (the 255-byte ACKed frame passes);
only the listening time is short above 211 bytes.

## 2. Gate level

**Netlist used: the Yosys gate netlist of the current `src/`** (`make yosys-sat` →
`build/yosys/tt_um_plumb_gates.v`, sha256 `b2382648dfc2c513ef51993b3fae80915d11cc588cd93769459e0e5701caf60c`,
32,131 Yosys internal cells, simulated with Yosys `simcells.v`), through the repository's
`test/Makefile.gate` (`--x-initial unique --x-assign unique`). `make yosys-sat` also passed its
SAT equivalence checks (log `build/judge/yosys_sat.log`). This is **not the routed netlist**: the
only routed netlist is Tiny Tapeout's CI layout of `cb02e83` (release `layout-cb02e83`), and
`src/` has changed since (`6a10754`, the 10BASE-T serializer: `PlumbCore.sv`,
`PlumbEthTxStep.sv`). See below for a run on that routed netlist as well.

```sh
nix develop -c make yosys-sat
PLUMB_CAPTURE_DIR=$PWD/build/judge/captures_gate PYTHONPATH=$PWD/docs/blind-trial/checkers/pjdl \
  nix develop -c make -C test -f Makefile.gate COCOTB_TEST_MODULES=test_blind_pjdl_checker \
  SIM_BUILD=sim_build_gate_gate_default COCOTB_RESULTS_FILE=$PWD/build/judge/gate_default.xml
```

**Default run on the Yosys gate netlist: PASS, 3/3, no violations, Lean lockstep on.**

```
PASS test_blind_pjdl_frames (1783423 cycles, Lean lockstep on)
** test_blind_pjdl_checker.test_blind_pjdl_frames          PASS    17834231.00   1147.20 s
** test_blind_pjdl_checker.test_blind_pjdl_carrier_sense   PASS     3101541.00    185.46 s
** test_blind_pjdl_checker.test_blind_pjdl_long_frame      PASS    22141631.00   1424.99 s
** TESTS=3 PASS=3 FAIL=0 SKIP=0                                    43077403.00   2757.65 s
```

The three gate-level pin captures are byte-identical to the RTL ones (`cmp`). `PJDL_LONG=1` was
not run at gate level (about 2.5 h at the measured 15.5 k ns/s, and its only failure is the
arithmetic of the T byte, which does not depend on the netlist).

**Routed netlist of `cb02e83` (extra, partial, stopped).** I also ran the same test on Tiny Tapeout's
routed post-place-and-route netlist (`gh release download layout-cb02e83`, `tt_um_plumb.v.gz`
sha256 `c3b220a7…fa967`, the checksum `test/run_routed_equiv.sh` pins; 112,054 instances, 4,808
flip-flops), with cell models generated from the IHP typ Liberty file (sha256 `34163f3e…124ad`,
as in `run_routed_equiv.sh`) by `yosys read_liberty -ignore_miss_func; write_verilog`. This
netlist is from an older `src/` (before the 10BASE-T serializer). PJDL uses no Ethernet hardware,
and lockstep with today's Lean model held for the whole stretch that ran.

```sh
nix develop -c make -C test -f Makefile.gate COCOTB_TEST_MODULES=test_blind_pjdl_checker \
  "VERILOG_SOURCES=build/judge/routed/liberty_models.v build/judge/routed/tt_um_plumb.routed.v" \
  "EXTRA_ARGS=--x-initial unique --x-assign unique -Wno-fatal -Wno-PINMISSING -Wno-DECLFILENAME ..." \
  SIM_BUILD=sim_build_gate_routed_default
```

It ran at about 200 cycles/s on a loaded machine, so the default run (4.3 M cycles) would have
taken about 6 hours. Following a resource limit set during the trial, I stopped it after the
first two frames of `test_blind_pjdl_frames` (cycle ~260,000). Both frames had no violation, Lean
lockstep held, and the cycle numbers were identical to RTL:

```
frame N=1 b4 T=3 answer=0x6 (after pulse 1) -> HOST_TX 0x06; t0=31712 medium free 31712 cyc; ... 1 keep-busy pulses [550] cyc, first 286 cyc after the frame
frame N=2 6858 T=4 answer=0x15 (after pulse 2) -> HOST_TX 0x15; t0=146000 ... 2 keep-busy pulses [550] cyc, first 288 cyc after the frame
```

This is supporting evidence, not a completed criterion. **The gate-level criterion rests on the
full default run on the Yosys gate netlist of the current `src/`.** The repository's formal check
`make routed-equiv` (`docs/VERIFICATION.md` §5) proves `src/` at `cb02e83` equivalent to that
routed netlist. It has not been rerun against today's `src/`.

## 3. Outside decoder (sigrok `pjdl`)

The checker's test runs through `LockstepHarness` (`test/test_plumb.py`), so `PLUMB_CAPTURE_DIR`
writes one VCD per test (`test/pin_capture.py`). The judge's script
`docs/blind-trial/pjdl/judge_sigrok.py` follows `scripts/sigrok_check.py`: it decodes only the
`ui7 = 0` segments (`run_segments`), writes each as a one-channel VCD at one sample per chip cycle
and feeds it with `-I vcd:downsample=20` (50 MHz), and uses a pull-down bus view:
`bus = uio_oe[0] ? uio_out[0] : uio_in[0]` (`uio_in` is the wired OR of the far end and other
nodes the bench drives back; released and undriven reads 0). Decoder: `-P pjdl:data=p.data:mode=1`.
The expected bytes and answers are rebuilt from the checker test's seeds (the same RNG calls), not
taken from the far end; they agree with the bytes the test log prints.

```sh
nix shell nixpkgs#sigrok-cli -c python3 docs/blind-trial/pjdl/judge_sigrok.py build/judge/captures
nix shell nixpkgs#sigrok-cli -c python3 docs/blind-trial/pjdl/judge_sigrok.py build/judge/captures_long --long
```

**Result: PASS for every capture** (default RTL, gate, and `PJDL_LONG=1` RTL), 0 sync-loss warnings:

```
== test_blind_pjdl_frames: 1783423 cycles, 9 ui7=0 segments, 9 frames decoded, 0 sync-loss warnings
   decoded frame 0: INIT b4 | after: 'WAIT 06'
   decoded frame 1: INIT 68 58 | after: 'WAIT 15'
   decoded frame 2: INIT 00 ff 68 | after: '06'
   decoded frame 3: INIT be 5a ab 0a be 26 be 5c c1 04 ef | after: 'WAIT 81'
   decoded frame 4: INIT ff | after: ''
   decoded frame 5: INIT 64 01 97 89 53 ff 17 66 28 08 86 60 c6 | after: 'WAIT 06'
   decoded frame 6: INIT 71 43 07 22 1b e6 7b | after: ''
   decoded frame 7: INIT f6 8f | after: ''
   decoded frame 8: INIT f9 50 | after: 'WAIT 06'
   ... all 9: expected bytes MATCH, response as expected
   negative control (bit 0 of byte 0 of frame 0 inverted, seg 0 cycle 58093): decoded b5 vs expected b4 -> DIFFERS (good)
== test_blind_pjdl_carrier_sense: 1 frame: INIT 9d 82 3a c0 3b | 'WAIT 06'; negative control 9c ... -> DIFFERS
== test_blind_pjdl_long_frame (default): 2 frames of 40 bytes, MATCH, 'WAIT 06' and no answer; negative control 32 d5 ... -> DIFFERS
== test_blind_pjdl_long_frame (PJDL_LONG=1): 2 frames of 255 bytes, MATCH, 'WAIT 06' and no answer; negative control -> DIFFERS
```

The decoder sees the frame initializer (`FRAME INIT`), every data byte, the keep-busy period
(`WAIT for sync response`) and the far end's answer byte (06, 15, 81) after it; for frame 2 the
answer comes right after the frame, without a keep-busy pulse, and is decoded as a byte with no
WAIT. Full outputs: `build/judge/sigrok_{default,gate,long}.txt` (not committed).

Negative control: one data-bit cell (2200 cycles) at bit 0 of byte 0 of the first frame of each
capture is inverted; the decode then differs (b4 → b5, 9d → 9c, 33 → 32) in every capture.

## Harness and integration changes by the judge

No change to the implementer's firmware, notes or tests, or to the checker's model, test or
self-test. No change to `test/`, `src/` or `scripts/`.

1. Command-line make variables only, to run several simulations in parallel from one checkout:
   `SIM_BUILD=sim_build/judge_<tag>` and `COCOTB_RESULTS_FILE=$PWD/build/judge/<tag>.xml`.
   Cannot hide a failure: they change only where the build and the results file go.
2. sigrok frame reading (`judge_sigrok.py`): the decoder's `frame_bytes` summary
   (`INIT b4 WAIT 06`) is emitted only when the decoder flushes a frame, which happens at the next
   `FRAME INIT` or a sync loss. Each `ui7 = 0` segment ends at the host's readback, so a frame with
   no answer, or answered with no keep-busy period, is never flushed (first attempt: 5 of 9 frames
   shown in `test_blind_pjdl_frames`, 1 of 2 in `long_frame`). The script therefore reads the
   per-symbol annotation classes `frame_init`, `byte`, `frame_wait` and `sync_loss`, which the
   decoder emits as it goes, and takes the first N bytes after each `FRAME INIT` as the frame
   (the decoder does not know N; in PJON it is in the header) and any further byte before the next
   `FRAME INIT` as the answer. Could it hide a failure? Not a wrong or missing byte, a wrong byte
   order, a missing frame, or an answer where none was expected (any extra byte fails the frame).
   It would not see a frame longer than N if the extra bytes looked like the answer, but the
   answer byte is also checked against the expected value, and the checker's far end checks the
   frame length independently.
3. Routed-netlist run (extra, section 2): `VERILOG_SOURCES` replaced on the command line by the
   Liberty-derived cell models and the routed netlist, and `EXTRA_ARGS` extended with
   `-Wno-fatal -Wno-PINMISSING` (Verilator otherwise stops on cell instances whose unused output
   pins are left unconnected in the routed netlist). Could it hide a failure? The warnings are
   about elaboration (unconnected outputs, widths); a functional difference would still show as a
   lockstep divergence or a far-end violation. The cell models come from the PDK Liberty
   `function`/`ff` groups, not the PDK's UDP Verilog models (Verilator does not read UDPs);
   `make routed-equiv` checks those Liberty models against the UDP models for every used cell.

## Implementer's wall time

About 30 minutes: 21:01:45 to 21:31:36 UTC on 2026-12-04 (`NOTES.md`; PR #33 opened 21:31:49 UTC,
commits 21:27:53 and 21:31:45 UTC). Limit 4 hours. The implementer reports about 10 of the 30
minutes in simulator builds and runs, and that fitting the 64-word lane memory (first design 77
words) took most of the thinking. The implementer's own tests (24/24 with `make test`) are not part
of the criteria.

## Documentation gaps (implementer, `NOTES.md`)

1. `docs/ISA.md` §3, §5 do not say that `HOST_RX` pops the FIFO, what the register gets when the
   FIFO is empty (the stale head entry; only `carry = 0` tells), or that a push into a full FIFO
   is dropped. Read from `lean/Plumb/Spec/Fifo.lean`.
2. No host-visible status while lanes run: readback (`0x7`) exposes only `hostTx`, only in
   `cfg_mode`, which pauses every lane; a host cannot poll "frame done" without stretching the
   wire. Not documented as a trade-off.
3. ISA.md's `JMP` row refers to a note that does not exist; the mnemonics `JC/JZ/JNZ`, the
   `WAITPIN_*`, `HOST_RX/TX`, `READ_PINS`, `WRITE_PINS`, `POLLEVT` aliases and the operand order of
   `OUTBIT/INBIT` exist only in `firmware/plumb_asm.py`; there is no assembler syntax section.
4. No "jump if carry clear" and no call/return: design limits that decide layout, not stated.
5. `OUTBIT` shift fill bit (0) not stated; `SHLC/SHRC` do not say it is the old carry.
6. `WAITPIN`: on which cycle it fires relative to the pin change, and that it has no time-out.
7. What unloaded IMEM words hold after a longer program was loaded (relevant to programs that rely
   on the PC wrapping).
8. `docs/ARCHITECTURE.md` does not say that `uio_in` reads the pad (the chip sees its own drive),
   nor how a test should model a pull-down/pull-up bus.
9. Adding a test means importing it in `test/test.py`; `test/Makefile.gate` runs only
   `test_plumb`; tests clock at 10 ns while the docs time everything at 50 MHz.
10. README says 22 cocotb tests, `docs/VERIFICATION.md` 21.

Judge's addition: `test/Makefile.gate` hard-codes `COCOTB_TEST_MODULES = test_plumb` (it can be
overridden on the command line, which the checker's README relies on, but this is not written
anywhere), and there is no documented way to simulate the routed netlist with Verilator (the
`GATES=yes` path needs the PDK's UDP models and Icarus).

## Checker's ambiguities (`CHECKER_NOTES.md`)

1. Whether the -5/+17 µs bit tolerance accumulates: applied per bit boundary on the nominal grid
   from the pad's falling edge.
2. The pad after a 1 in bit 7 has no rising edge: timed from the end of the byte, extrapolated
   from the sender's own bit rate.
3. "One byte" in the medium-free rule: 110 + 9·44 = 506 µs, + 13 µs latency = 25,950 cycles.
4. Response timeout: "up to twice the maximum expected latency" vs "20 µs · length + latency";
   the latter (what PJON computes) is required, the former only logged.
5. Keep-busy cadence not given: gaps up to the 13 µs latency allowed (the program uses ~5.7 µs).
6. With bit 7 of the last byte = 0 the end of the frame is invisible; the nominal end is used and
   the far end is told N.
7. NAK = 0x15 is PJON's `PJON_NAK`, not in the PJDL spec; the test also answers an arbitrary byte.
8. When the far end answers ("synchronises on the falling edge of the last high bit"): after
   keep-busy pulse k, or right after the frame (k = 0).
9. "Exclusive" tolerances taken as inclusive (one cycle of difference at 20 ns).
10. Contention: any cycle with the chip driving while another node drives is reported, high or
    low, since push-pull against another driver is a short.

## Sources consulted where the spec was unclear

Both sides read the public PJDL v5.0 specification and, where it is unclear, **PJON's reference
implementation** (`SoftwareBitBang.h`, `Timing.h`), **not the sigrok decoder** (the oracle). The
implementer used it for the preamble default (`SWBB_PREAMBLE = 1`), the keep-busy pulses and the
response format; the checker for how a receiver samples and how a sender keeps the line busy (and
used the spec's numbers where `Timing.h` differs, e.g. 40/112 µs on AVR). Both state they did not
read `decoders/pjdl/` in libsigrokdecode. The sigrok decoder and PJON's code are related (both
follow the same spec and PJON's behaviour), so agreement between them is not fully independent;
the decoder was run by the judge only.

## Files

- `docs/blind-trial/pjdl/judge_sigrok.py`: the sigrok check (section 3).
- `docs/blind-trial/pjdl/judge_boundary_test.py`: the 211/212-byte boundary run (section 1).
- Logs and captures are under `build/judge/` in the judge's checkout and are not committed.
