# Blind trial, cec: judge's result

Judge run on 2026-12-04, branch `blind/cec-judge` = `origin/main` (`3a22b83`) + `origin/blind/cec`
(`d5cbf42`, PR #40) + `origin/blind/cec-checker` (`4cb1153`, PR #47), merged without conflicts.
`src/` is identical to main's. Toolchain: `nix develop` (Verilator 5.054, cocotb 2.1.0, Yosys 0.71),
`plumb-golden` built with `nix develop -c lake build plumb-golden` before the runs (lockstep is ON
in every run below; the checker's test refuses to run without it unless `CEC_GOLDEN=0`, which was
never set). Program: `firmware/programs/blind_cec.pasm`, 64/64 words, sha256 `c533f725…0eea`,
unchanged from `blind/cec`. The checker's files are unchanged from `blind/cec-checker`.

## Outcome: subset (initiator only)

| Criterion | Result |
| --- | --- |
| 1. RTL, Verilator, Lean lockstep | **PASS**, all four tests a–d, no violation, no harness fix |
| 2. Gate level | **PASS**, all four tests a–d, on the Yosys gate netlist synthesized from current `src/` (the routed netlist predates current `src/` and was not simulated) |
| 3. Outside decoder (`sigrok-cli -P cec`, pinned decoder) | **PASS**: all 13 frames of the four captures decode to the expected header and blocks with the expected ACK / NACK, no decoder warning; both negative controls decode differently |

All three criteria pass, on the subset the implementer stated in INTERFACE.md and NOTES.md and the
checker tested. The implementer's NOTES.md claims "full (initiator role)"; the checker argues, and
the judge agrees, that this is a **subset**, not the full role: a CEC device is also a follower
(it must acknowledge frames addressed to it, CEC 6.1.2), and this program does not receive or
acknowledge anything. Re-transmission (CEC 7.1, "shall be attempted at least once", up to 5) is left
to the host: the program reports the failure and the host pushes the message again (exercised once
in test d). Error-notification detection (CEC 7.4, a "should" for the initiator) is not done and not
tested.

**The subset:** CEC initiator on one open-drain line (`uio[0]`, lane 2): signal free time (always the
7-period figure, 16.9 to 17.2 ms of high line, restarted when the line goes low), start bit, header
and 0 to 15 data blocks (1 to 16 bytes, more than 4 streamed live), EOM from the host FIFO running
empty, ACK read at 1.05 ms with the broadcast inversion, read-back of every bit sent as 1
(arbitration loss in the header, bus error after it), stop after the first failure, status byte in
HOST_TX (04 done, 01 lost / bus error, 03 NACK before the last block, 09 NACK on the last block, 32 EOM
read back 0). Not covered: receiving / acknowledging as a follower, automatic retry, error
notification, the shorter 3- and 5-period signal free times (allowed: Plumb only gives up priority).

## 1. RTL (Verilator, Lean lockstep): PASS

Commands (one per test, the four in parallel, each with its own build directory; `X` = a, b, c, d):

```
nix develop -c lake build plumb-golden
nix develop -c make -C test SIM=verilator SIM_BUILD=sim_build/cec_X \
  COCOTB_TEST_MODULES=judge_cec_capture COCOTB_TEST_FILTER=test_cec_X_ \
  PYTHONPATH=$PWD/docs/blind-trial/checkers/cec:$PWD/docs/blind-trial/cec \
  JUDGE_CAPTURE_DIR=$PWD/build/cec_rtl
```

`judge_cec_capture` is the judge's pin-capture wrapper (see "Integration" below): it re-exports the
checker's four test objects unchanged, so the tests that run are
`test_blind_cec_checker.test_cec_*` (as the results show).

```
test_cec_a_directed_and_broadcast
  directed poll 4->0: 40 -> status 0x04, line 40, SFT 7.22 periods, start low 182541 period 227355, cycles 4099..2314324
  directed 4 blocks: 40444105 -> status 0x04, line 40444105, SFT 8.37 periods, ..., cycles 2314324..8219413
  broadcast 2 blocks: 4f36 -> status 0x04, line 4f36, SFT 8.37 periods, ..., cycles 8219413..11727882
  directed NACK on last block: 408f -> status 0x09, line 408f, ..., cycles 11727882..15236351
  absent destination 8: header NACK: 484647 -> status 0x03, line 48, ..., cycles 15236351..17546637
  broadcast poll rejected: 4f -> status 0x09, line 4f, ..., cycles 17546637..19856796
  Lean lockstep: 20074228 cycles bit-exact (waited 309 s for the golden model)
  ** test_blind_cec_checker.test_cec_a_directed_and_broadcast   PASS   (987 s sim)
test_cec_b_streamed_16_blocks
  directed 16 blocks, streamed: 4047504c554d42204345432031364221 -> status 0x04,
    line 4047504c554d42204345432031364221, SFT 7.22 periods, ..., cycles 4163..20288270
  Lean lockstep: 20505702 cycles bit-exact (waited 331 s for the golden model)
  ** test_blind_cec_checker.test_cec_b_streamed_16_blocks   PASS   (976 s sim)
test_cec_c_streamed_nack_and_reject
  directed 6 blocks, NACK block 4: 406448454c4f -> status 0x03, line 406448454c, ..., cycles 4163..7107562
  broadcast 5 blocks, reject block 2: 4f84100004 -> status 0x03, line 4f8410, ..., cycles 7107562..11814404
  broadcast 5 blocks, accepted: 4f87000c03 -> status 0x04, line 4f87000c03, ..., cycles 11814404..18917739
  Lean lockstep: 19135171 cycles bit-exact (waited 282 s for the golden model)
  ** test_blind_cec_checker.test_cec_c_streamed_nack_and_reject   PASS   (884 s sim)
test_cec_d_arbitration
  arbitration lost to 3->0: 4004 -> status 0x01, line 30, SFT 7.22 periods, ..., cycles 4099..2228612
  retry after losing: 4004 -> status 0x04, line 4004, SFT 7.81 periods, ..., cycles 2228612..5754434
  arbitration won against 5->0: 409f -> status 0x04, line 409f, SFT 8.37 periods, ..., cycles 5754434..9262903
  Lean lockstep: 9480335 cycles bit-exact (waited 150 s for the golden model)
  ** test_blind_cec_checker.test_cec_d_arbitration   PASS   (462 s sim)
** TESTS=1 PASS=1 FAIL=0 per test, 4/4
```

Violations reported by the checker: **none**, in any test (every rule in CHECKER_NOTES.md is a hard
check; a violation fails the test with its cycle and rule id). Lockstep: 69,195,436 chip cycles in
all, every one compared with `plumb-golden`, no divergence. Plumb's start bit is 182,541 cycles low
(3.651 ms) and 227,355 cycles long (4.547 ms) in every frame, as INTERFACE.md states.

Advisory notes the checker logged (not failures, by its ambiguity 2): the signal free time was
above the upper bound of the applicable Table 4 row five times: cycle 3,107,844 (test d, 7.81
periods, row "< 7", the retry after losing); cycles 16,098,295 and 18,408,452 (test a) and
7,969,570 and 12,676,411 (test c), 8.37 periods, row "< 5" (a new frame after a failed one). Plumb
always waits the 7-period figure and the measured time includes the host's own delay; a longer wait
only gives up priority.

Wall time of the RTL runs (in parallel, Verilator build included, load average about 66 on 32
cores): a 1289 s, b 1272 s, c 1195 s, d 744 s; about 21.5 min for all four.

## 2. Gate level

### Netlist provenance

- **Routed netlist: does not match current `src/`.** The only routed netlist published is the Tiny
  Tapeout CI release `layout-cb02e83` (`gh release list`: "Routed layout (Tiny Tapeout CI,
  cb02e83)", the only release). Since `cb02e83`, `git diff --stat cb02e83 HEAD -- src/` gives
  `src/PlumbCore.sv | 527 ++-` and `src/PlumbEthTxStep.sv | 596 +++` (last `src/` change `6a10754`,
  the 10BASE-T serializer). `test/gate_level_netlist.v` does not exist and `PDK_ROOT` is not set,
  so the checker's `GATES=yes` route could not run. The gate-level runs use the Yosys netlist of
  current `src/`, as instructed.
- **Netlist used:** `build/yosys/tt_um_plumb_gates.v`, generated exactly as step [1/6] of
  `test/run_yosys_checks.sh` (the netlist `test/Makefile.gate` reads), from this branch's `src/`
  (identical to `origin/main` `3a22b83`):

  ```
  nix develop -c yosys -p "read_verilog -sv src/PlumbPinXbar.sv src/PlumbEventXbar.sv \
    src/PlumbCodecStep.sv src/PlumbRxFifo.sv src/PlumbEthTxStep.sv src/PlumbLaneStep.sv \
    src/PlumbCore.sv src/tt_um_plumb.sv; hierarchy -check -top tt_um_plumb; \
    synth -top tt_um_plumb; stat -top tt_um_plumb; write_verilog -noattr build/yosys/tt_um_plumb_gates.v"
  ```

  Yosys 0.71; 32,131 cells (generic Yosys cells, `simcells.v`); sha256
  `b2382648dfc2c513ef51993b3fae80915d11cc588cd93769459e0e5701caf60c` (the same hash the lpc judge
  recorded: `src/` has not changed since). `test/Makefile.gate` simulates it with Verilator
  `--x-initial unique --x-assign unique` (random power-up flop state). This is a synthesized gate
  netlist, not the IHP-mapped, placed and routed one.

### Runs

```
nix develop -c make -C test -f Makefile.gate SIM=verilator SIM_BUILD=sim_build_gate_cec_X \
  COCOTB_TEST_MODULES=judge_cec_capture COCOTB_TEST_FILTER=test_cec_X_ \
  PYTHONPATH=$PWD/docs/blind-trial/checkers/cec:$PWD/docs/blind-trial/cec \
  JUDGE_CAPTURE_DIR=$PWD/build/cec_gate
```

All four tests were run (not only a and d), in parallel, started before a resource limit asked for
at most two simulations at a time; no simulation was started after it.

```
test_cec_a_directed_and_broadcast   statuses 04 04 04 09 03 09, lines 40 / 40444105 / 4f36 / 408f / 48 / 4f
  Lean lockstep: 20074228 cycles bit-exact (waited 93 s for the golden model)
  ** test_blind_cec_checker.test_cec_a_directed_and_broadcast   PASS   (3260 s sim)
test_cec_b_streamed_16_blocks       status 04, line 4047504c554d42204345432031364221
  Lean lockstep: 20505702 cycles bit-exact (waited 93 s for the golden model)
  ** test_blind_cec_checker.test_cec_b_streamed_16_blocks   PASS   (3382 s sim)
test_cec_c_streamed_nack_and_reject statuses 03 03 04, lines 406448454c / 4f8410 / 4f87000c03
  Lean lockstep: 19135171 cycles bit-exact (waited 87 s for the golden model)
  ** test_blind_cec_checker.test_cec_c_streamed_nack_and_reject   PASS   (3157 s sim)
test_cec_d_arbitration              statuses 01 04 04, lines 30 / 4004 / 409f
  Lean lockstep: 9480335 cycles bit-exact (waited 57 s for the golden model)
  ** test_blind_cec_checker.test_cec_d_arbitration   PASS   (1938 s sim)
** TESTS=1 PASS=1 FAIL=0 per test, 4/4
```

Every per-message line (statuses, decoded line bytes, SFT, start-bit timing, cycle ranges) is the
same as in the RTL runs, and so are the five advisory signal-free-time notes. Violations: **none**.
The gate-level pin captures are byte-identical to the RTL ones (`cmp` on all four `.rle` files).
Wall time (in parallel, build included): a 3822 s, b 3925 s, c 3727 s, d 2491 s; about 65 min.

## 3. Outside decoder (sigrok): PASS

- `sigrok-cli` 0.8.0 from `nix shell nixpkgs#sigrok-cli`; libsigrokdecode store path
  `libsigrokdecode-0.5.3-unstable-2024-10-01`. Its `decoders/` tree was compared with `diff -r`
  against the GitHub archive of libsigrokdecode commit `71f451443029322d57376214c330b518efd84f88`:
  the only difference is the non-Python `edid/config` file, and `decoders/cec/` is identical. So the
  decoder used **is** the pinned one.
- Capture: the checker's bench has no `PLUMB_CAPTURE_DIR` hook and fast-forwards the RTL, so
  `test/pin_capture.py` (one sample per cycle in Python) does not apply. The judge's wrapper
  `docs/blind-trial/cec/judge_cec_capture.py` records, run-length, every cycle the bench observes:
  `ui_in[7]`, the wired-AND CEC line (`0` if Plumb's `uio_oe[0]` is on with `uio_out[0] = 0`, or the
  follower, or the second initiator pulls low; the value the bench feeds back on `uio_in[0]`), and
  Plumb's `uio_oe[0]` / `uio_out[0]`. Between observed cycles nothing changes (the fast-forward wakes
  on any output change and on every model event), so the run-length record is exact per cycle.
- Script: `docs/blind-trial/cec/judge_sigrok_cec.py`, following `scripts/sigrok_check.py`: VCD at
  one sample per chip cycle, `-I vcd:downsample=20` (50 MHz), `-P cec:cec=p.cec`. It also checks the
  electrical view on the capture: Plumb never drives `uio[0]` high, the line is low whenever Plumb
  pulls low, and config mode is never entered while Plumb pulls low (0 issues in every capture).

```
python3 -I docs/blind-trial/cec/judge_sigrok_cec.py build/cec_rtl
```

### View A: `ui7 = 0` segments, each decoded on its own (as `scripts/sigrok_check.py` does)

Every byte of every frame decodes correctly, with the right EOM, in all four captures, and every
ACK bit of a non-final block decodes as ACK (a: 5, b: 15, c: 10, d: 2), with no decoder warning. But
no frame is *completed* in this view: the test reads the status (config mode, `ui7 = 1`) shortly after
each frame, which ends the segment, and the decoder reports the final ACK bit of a frame only after
a further falling edge or 4.1 ms of quiet line (`max_ack_len_samples`, 2 x 2.05 ms). In test d's
first message the readback even falls inside the follower's ACK pulse on the competitor's frame
(line low 2,171,045..2,246,045, config mode 2,228,547..2,228,740). The segment end is an artifact of
how the test reads its status, not of the wire: during config mode Plumb's driver is forced off and
the CEC line keeps the level the other devices give it, which the capture records. (Measured on test
d, frame 2: with the segment cut 427,000 cycles after the last ACK's rising edge sigrok still reports
no final ACK; padding the same segment with 300,000 more idle cycles makes it appear; so the
decoder also needs some slack beyond its 205,000-sample timeout before the end of the input.)

### View B: the whole CEC line, one segment

The bus line through the config-mode stretches too, which is what any device on the CEC wire sees:

```
## test_cec_a_directed_and_broadcast: view B (whole line): PASS (20074228 cycles)
  ok  expected 40 ACK  | decoded 40 | HDR: Playback_1, TV | OPC: PING | R: ACK
  ok  expected 40:44:41:05 ACK  | decoded 40:44:41:05 | HDR: Playback_1, TV | OPC: USER_CONTROL_PRESSED | OPS: 0x41, 0x05 | R: ACK
  ok  expected 4f:36 ACK  | decoded 4f:36 | HDR: Playback_1, Broadcast | OPC: STANDBY | R: ACK
  ok  expected 40:8f NACK | decoded 40:8f | HDR: Playback_1, TV | OPC: GIVE_DEVICE_POWER_STATUS | R: NACK
  ok  expected 48 NACK | decoded 48 | HDR: Playback_1, Playback_2 | OPC: NONE. Aborted cmd | R: NACK
  ok  expected 4f NACK | decoded 4f | HDR: Playback_1, Broadcast | OPC: PING | R: NACK
## test_cec_b_streamed_16_blocks: view B (whole line): PASS (20505702 cycles)
  ok  expected 40:47:50:4c:55:4d:42:20:43:45:43:20:31:36:42:21 ACK  | decoded 40:47:50:4c:55:4d:42:20:43:45:43:20:31:36:42:21 | HDR: Playback_1, TV | OPC: SET_OSD_NAME | OPS: 0x50, 0x4c, ... 0x21 | R: ACK
## test_cec_c_streamed_nack_and_reject: view B (whole line): PASS (19135171 cycles)
  ok  expected 40:64:48:45:4c NACK | decoded 40:64:48:45:4c | HDR: Playback_1, TV | OPC: SET_OSD_STRING | OPS: 0x48, 0x45, 0x4c | R: NACK
  ok  expected 4f:84:10 NACK | decoded 4f:84:10 | HDR: Playback_1, Broadcast | OPC: REPORT_PHYSICAL_ADDRESS | OPS: 0x10 | R: NACK
  ok  expected 4f:87:00:0c:03 ACK  | decoded 4f:87:00:0c:03 | HDR: Playback_1, Broadcast | OPC: DEVICE_VENDOR_ID | OPS: 0x00, 0x0c, 0x03 | R: ACK
## test_cec_d_arbitration: view B (whole line): PASS (9480335 cycles)
  ok  expected 30 ACK  | decoded 30 | HDR: Tuner_1, TV | OPC: PING | R: ACK
  ok  expected 40:04 ACK  | decoded 40:04 | HDR: Playback_1, TV | OPC: IMAGE_VIEW_ON | R: ACK
  ok  expected 40:9f ACK  | decoded 40:9f | HDR: Playback_1, TV | OPC: GET_CEC_VERSION | R: ACK
```

No decoder warning (`Invalid pulse`, `Expected START`, `Bit pulse exceeds total pulse timespan`,
`Incomplete byte`, ...) in any capture. The frames are what the CEC wire carries: a NACK ends the
frame where Plumb stops (`40:64:48:45:4c`, 5 of 6 blocks; `4f:84:10`, 3 of 5; `48`, header only, EOM
0, "Aborted cmd"); the broadcast inversion is applied (a broadcast whose ACK bit is pulled low is
NACK); in test d the first frame on the wire is the winning competitor's `30` (Plumb, address 4,
backed off on the second address bit), then Plumb's retry `40:04`, then Plumb's `40:9f`, which won
against `50:00`. The expected list is the checker's test table, not the decode.

### Negative controls: PASS

On test a's capture (whole-line view):

1. **One data bit flipped.** The low time of data bit 1 of block 1 of the second frame (`0x44`, that
   bit is a 1) is stretched from 29,953 cycles to 75,000 (a logical 0). The decode changes to
   `40:04:41:05 | HDR: Playback_1, TV | OPC: IMAGE_VIEW_ON | OPS: 0x41, 0x05 | R: ACK`; the other five
   frames are unchanged. `decoded differently, as 40:04:41:05: True`.
2. **`scripts/sigrok_check.py` style:** the line inverted for one bit period (120,000 cycles),
   starting half a bit after the middle edge. The `4f:36` frame no longer decodes; the decoder
   reports `Bit pulse exceeds total pulse timespan`, `Invalid pulse: Wrong timing` and 14 x
   `Expected START: BIT found`, then resynchronises on the next start bit.
   `expected decode no longer matches: True`.

The same script on the gate-level captures (`build/cec_gate`) gives byte-identical output
(`diff` of the two reports is empty): PASS, both negative controls included.

## Integration (judge's changes, none to the firmware or the checker)

- `docs/blind-trial/cec/judge_cec_capture.py` (new): imports `test_blind_cec_checker`, re-exports its
  four `@cocotb.test` objects, and wraps `CecBench._observe`, `CecBench.tick` and `CecBench.close`:
  each wrapper calls the original first and returns its result unchanged; the additions only read
  `self.line` and the chip outputs into a list, remember the `ui_in` of the current `tick`, and write
  the list to `JUDGE_CAPTURE_DIR` after `close` (in a `finally`, so exceptions still propagate). Could
  it hide a failure? No: no model, check, stimulus, expectation or timing is changed, nothing is
  caught, and the test names in the results are the checker's
  (`test_blind_cec_checker.test_cec_*`).
- Make variables: `COCOTB_TEST_MODULES=judge_cec_capture` (instead of `test_blind_cec_checker`),
  `COCOTB_TEST_FILTER` per test, a separate `SIM_BUILD` per run so the four can run in parallel (as
  the checker's README suggests), and for gate level `-f Makefile.gate` instead of `GATES=yes`
  (the latter needs the IHP PDK and a routed netlist; see above). None changes what is checked.
- `docs/blind-trial/cec/judge_sigrok_cec.py` (new): the outside-decoder step above.
- The firmware was copied by the merge of `blind/cec`; the README's `git show ... > blind_cec.pasm`
  step was not needed.

The checker's model self-test also passes on this branch:
`python3 -I docs/blind-trial/checkers/cec/selftest_cec_model.py` -> `28/28 passed`.

## Implementer

- Wall time (NOTES.md): start 2026-12-04 21:01:30 UTC, end 22:04:55 UTC, **1 h 03 min 25 s** of the
  4 h limit (NOTES.md rounds it to "about 1 h 05 min"; the notes commit `d5cbf42` is timed
  22:04:57 UTC). Most of it, per the notes, waiting on a 33-minute lockstep simulation.
- Program: lane 2, `blind_cec.pasm`, 64/64 words.
- Self-declared outcome: "full (initiator role)", receive not done. Judged **subset** (above).
- The implementer's own tests (`test/test_blind_cec.py`, test_20 and test_21) were not rerun by the
  judge; the pass criteria use the checker's test.

### Documentation gaps the implementer listed (NOTES.md, condensed)

1. `HOST_RX` on an empty FIFO: ISA.md does not say the register gets the stale byte at the read
   pointer (`Fifo.lean`); a program must branch on carry first.
2. FIFO overflow and flushing undocumented: a push to a full FIFO is silently dropped, the host
   cannot see the fill level, soft reset (`0x6`) keeps the FIFOs; an aborting protocol must drain the
   rest in firmware and tell the host not to push more.
3. `SHLC` / `SHRC` in ISA.md §3.1 read as if the new carry is shifted in; Lean rotates the old carry
   in.
4. Assembler syntax (pseudo-mnemonics `JC`, `JZ`, `JNZ`, `HOST_RX`, `HOST_TX`, `SETC`, `WAITPIN_*`;
   operand order of `OUTBIT` / `INBIT`) only in `plumb_asm.py`; delays and jump targets are silently
   masked to 6 bits, so out-of-range values assemble to a different instruction.
5. Millisecond timing: `NOP` covers at most 256 cycles, every CEC phase is a loop; `DJNZ` on 0 runs
   256 times, the idiom that made the program fit, is not documented.
6. Status readback: `hostTx` is readable only in config mode (pausing all lanes) and `hostTxVld` is not
   visible, so programs need their own "busy" value.
7. No call / indirect jump, yet README / ISA.md say common protocols "fit comfortably within 64
   instructions": the CEC initiator needs exactly 64 after aggressive sharing, no room for receive.
8. Testing ms-scale protocols: the `test_plumb.py` lockstep does one pipe round trip per cycle
   (~8,000 cycles/s); how to run one test or module (`COCOTB_TEST_FILTER`, `COCOTB_TEST_MODULES`) or
   add one is undocumented. (The implementer batched the golden model; so did the checker.)
9. Tests run a 10 ns clock while the docs and `pin_capture.py` count 20 ns cycles.
10. ISA.md's `JMP` row refers to a "Note below" that is inline in the same cell.
11. Event-bus semantics (`evtIn` = OR of all four lanes' `evtOut`, own lane included) only in
    `Crossbar.lean`.

Judge's addition, from this run: the checker's bench (like any fast-forwarding bench) cannot use
`test/pin_capture.py`, which samples every cycle in Python; nothing documents capturing pins from a
long, fast-forwarded test.

## Checker's notes (CHECKER_NOTES.md, condensed)

- **Subset legitimacy.** Initiator only is a legitimate, clearly bounded subset under RULES.md, not
  the full device: a real CEC device is also a follower and must acknowledge frames addressed to it
  (CEC 6.1.2). Error-notification detection is the followers' job (CEC 7.4); the initiator *should*
  stop after one, which this program does only when the notification lands on a bit it sends as 1
  (status 01); not tested. Retries (CEC 7.1, at least once, up to 5) are done by the host; the
  program's 7-period wait meets the 3-period retry minimum; test d does one host retry.
- **Ambiguities and choices:** (1) the signal free time is measured from the falling edge of the
  previous frame's final bit on the line; Plumb's "line high since taking byte 0" is always at least
  as long; first frame: 5 periods since the run start. (2) Table 4 upper bounds are advisory notes,
  not failures (a longer wait only loses priority; the measured time includes the host's delay).
  (3) "Nominal bit period" = 2.4 ms. (4) A 1 read as 0 after the address bits is a bus error, not
  arbitration (CEC 7.1 vs 9); both stop the frame, both status 01. (5) Maximum length taken as 16
  blocks including the header. (6) The follower's ACK starts one cycle after the falling edge.
  (7) Simultaneous start: the competitor starts one cycle (20 ns) after Plumb's falling edge.
  (8) Competitor uses nominal 4.5 / 2.4 ms against Plumb's 4.547 / 2.396 ms, drifting up to ~60 us
  over the header; timing rules are checked on Plumb's own pull-down, so the drift cannot mask a chip
  error. (9) Error notification (3.36..3.84 ms) overlaps the start-bit window; not exercised.
  (10) "Stop after the first failing bit", the status codes, the streaming schedule and "one message
  at a time" come from INTERFACE.md, not the spec; continuing after a NACK is treated as a violation.
- The bench was first validated on the RTL with a throwaway probe program (`probe/`, ignored here):
  a clean all-ones frame passes, and the same program against a winning competitor is flagged with
  `dut.must_stop` at each extra bit.

## Judge's notes

- Files added by the judge: this file, `judge_cec_capture.py`, `judge_sigrok_cec.py`. No harness fix
  to the checker's test was needed; the firmware and the checker's model, checks and plans are
  untouched.
- Implementer's NOTES.md says "Outcome: full (initiator role)"; the checker says subset; this result
  records **subset**, for the checker's reason (no follower / acknowledge side, retries by the host).
- Criterion 3 passes on the whole-line view (view B). On the strict per-`ui7 = 0`-segment view
  (view A) every byte, EOM and non-final ACK decodes correctly, but the last ACK of each frame falls at
  a segment end and is not reported (explained above); whether view B is the right reading of
  "decodes the pin capture" for an open-drain bus is the judge's call, stated here so it can be
  checked: config mode forces Plumb's driver off, it does not change what is on the wire.
- Build products (`build/`, `test/sim_build*`) and the full logs are not committed; the commands above
  regenerate them.
