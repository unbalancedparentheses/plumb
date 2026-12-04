# Blind trial, ir_irmp: judge's result

Judge run on 2026-12-04, branch `blind/ir_irmp-judge` = `origin/main` (`e86a75d`) + `origin/blind/ir_irmp`
(`92739a7`, PR #35) + `origin/blind/ir_irmp-checker` (`d5f81f4`, PR #43), merged without conflicts.
`src/` is identical to main's (`e86a75d`, and to the later `3a22b83`, which changed no file in `src/`).
Toolchain: `nix develop` (Verilator 5.054, cocotb 2.1.0, Yosys 0.71). `plumb-golden` was built with
`nix develop -c lake build plumb-golden` before the runs; the Lean lockstep is on in every run below
(each protocol test ends with "N cycles bit-exact against the Lean model (batched lockstep)", or,
for the failing tests, its lockstep comparison ran and passed before the receiver assertion; see 1).

## Outcome: subset

| Protocol (implementer's declared subset) | RTL + lockstep | Gate level | sigrok `ir_irmp` | Outcome |
| --- | --- | --- | --- | --- |
| NEC (standard + extended 16-bit address), NEC repeat code at 108 ms | PASS, 3 seeds | PASS (full and quick) | PASS¹ | **passes** |
| Philips RC-5 (incl. RC-5X, toggle) | PASS, 3 seeds | PASS (full and quick) | PASS | **passes** |
| Samsung32 | PASS, 3 seeds; **FAIL** for custom byte `0xFF` (repeat period 113.645 ms, limit 113.4 ms) | PASS (full and quick) | PASS¹ | **subset**: every frame correct; held-key repeat period met except when both custom bytes are `0xFF` |
| Sony SIRC 12/15/20 | **FAIL**, every seed: repeat period 63.0 to 64.8 ms, nominal 45 ms ±5 % | quick PASS (single frame); full **FAIL**, same violation as RTL | PASS | **subset**: every frame correct; held-key repetition at 45 ms not met |

¹ Only with the trailing idle of the capture extended by 5 ms (judge's integration fix, below): the
checker's trace ends 15.03 to 15.47 ms (seeds 2026, 1, 7, 712) after the last stop mark, and IRMP reports a frame that ends
in a stop mark only after 15.5 ms of darkness. As recorded, the last NEC and the last Samsung32 frame
of each capture are not reported; everything else is identical.

**The subset, as the judge states it:** the transmitter role (demodulated, TSOP-style active-low
output on `uo_out[4]` and the modulated carrier on `uo_out[5]`) for NEC (with extended address and
repeat codes at a 108 ms period), Samsung32, Sony SIRC 12/15/20 and Philips RC-5/RC-5X, with every
frame's timing, fields and carrier conformant, **excluding held-key repetition for SIRC** (the
firmware's fixed 72-space-unit gap makes the minimum SIRC period about 61 to 69 ms, against 45 ms)
**and for Samsung32 frames whose custom byte is `0xFF`** (period 113.645 ms against 108 ms ±5 %).
All other IRMP protocols (about 45: RC-6, JVC, Kaseikyo, Denon, ...) are outside the subset, as the
implementer declared. On these terms criteria 1, 2 and 3 all pass. Strictly, criterion 1 as written
("the checker's test passes") fails on the full declared subset, because `test_ir_03_sirc` fails on
every seed; RULES.md's **full** is therefore not met, and the outcome is **subset**, with SIRC and
Samsung32 repetition excluded. This is not "does not fit": the chip could space frames 45 ms apart;
the limit is the implementer's fixed inter-frame gap, which `INTERFACE.md` documents ("72 space
units ... before the next header is read"; "Repeat timing beyond that is up to the host").

## 1. RTL (Verilator `-O2`, Lean lockstep)

```
nix develop -c lake build plumb-golden
git checkout origin/blind/ir_irmp -- firmware/programs/blind_ir_irmp.pasm firmware/programs/blind_ir_irmp_mod.pasm   # already there after the merge
PLUMB_CAPTURE_DIR=$PWD/build/captures_rtl_2026 PYTHONPATH=$PWD/docs/blind-trial/checkers/ir_irmp \
  nix develop -c make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_ir_irmp_checker \
    SIM_BUILD=sim_build/rtl_verilator_o2 BUILD_ARGS="OPT_FAST=-O2 OPT_SLOW=-O1 OPT_GLOBAL=-O2"
```

and the same with `IR_SEED=1` and `IR_SEED=7` (each on a copy of the built `sim_build`, with its own
`COCOTB_RESULTS_FILE` and capture directory). The test is randomized by `IR_SEED` (addresses,
commands, toggle); the default is 2026. No harness change was needed for criterion 1.

### Results, seed 2026 (default)

```
PASS receiver self-test: 576 clean sequences, 25 faults detected
PASS batched harness self-check: UART ['0xa5', '0x3c']; 1979 cycles bit-exact against the Lean model (batched lockstep)
  decoded at cycle 288234: NEC(b0=0xE6, b1=0x19, b2=0x77, b3=0x88)
  decoded at cycle 5745459: NEC_REPEAT()
  decoded at cycle 11118294: NEC_REPEAT()
  decoded at cycle 13762519: NEC(b0=0x6A, b1=0x26, b2=0x24, b3=0xDB)
  mark lengths (us) [562.6, 9001.6]; carrier periods (cycles) [1339, 1350]; carrier high (cycles) [440]
PASS nec: 4 frames decoded with no violation; 17864615 cycles bit-exact against the Lean model (batched lockstep)
  decoded at cycle 288234: SAMSUNG32(b0=0xFB, b1=0xFB, b2=0x6C, b3=0x93)
  decoded at cycle 5857979: SAMSUNG32(b0=0xFB, b1=0xFB, b2=0x6C, b3=0x93)
  decoded at cycle 11427724: SAMSUNG32(b0=0xA, b1=0xA, b2=0x67, b3=0x98)
PASS samsung32: 3 frames decoded with no violation; 15132666 cycles bit-exact against the Lean model (batched lockstep)
  decoded at cycle 290116: SIRC12(cmd=0x10, addr=0x15)
  decoded at cycle 3441277: SIRC12(cmd=0x10, addr=0x15)
  decoded at cycle 6592438: SIRC15(cmd=0x45, addr=0xC5)
  decoded at cycle 10013698: SIRC20(cmd=0x6, addr=0x19, ext=0x2C)
  mark lengths (us) [600.2, 1200.4, 2400.9]; carrier periods (cycles) [1250, 1261]; carrier high (cycles) [440]
AssertionError: sirc: 1 receiver violations:
    cycle 3441277: SIRC12 repeated after 63.023 ms start to start, expected 45.000 ms +-5%
  decoded at cycle 304572: RC5(toggle=0x0, addr=0x1C, cmd=0x1)
  decoded at cycle 5950870: RC5(toggle=0x0, addr=0x1C, cmd=0x1)
  decoded at cycle 10441234: RC5(toggle=0x1, addr=0x14, cmd=0x63)
  mark lengths (us) [889.2, 1778.4]; carrier periods (cycles) [1389, 1400]; carrier high (cycles) [440]
PASS rc5: 3 frames decoded with no violation; 12454962 cycles bit-exact against the Lean model (batched lockstep)
** test_ir_00_receiver_model_selftest      PASS
** test_ir_00b_batched_harness_selfcheck   PASS
** test_ir_01_nec                          PASS   571 s
** test_ir_02_samsung32                    PASS   468 s
** test_ir_03_sirc                         FAIL   366 s
** test_ir_04_rc5                          PASS   424 s
** TESTS=6 PASS=5 FAIL=1 SKIP=0                  1832 s
```

`test_ir_03_sirc`: in `run_protocol` the lockstep comparison (`h.check_lockstep()`) runs before the
receiver assertion and raises on any divergence; it did not, so the SIRC run was also bit-exact
against the Lean model. The single failure is the receiver's period rule. All four SIRC frames
decoded correctly with no timing, field or carrier violation.

### Every violation the checker reported, with its cycle

| Seed | Test | Cycle | Violation |
| --- | --- | --: | --- |
| 2026 | `test_ir_03_sirc` | 3,441,277 | SIRC12 repeated after 63.023 ms start to start, expected 45.000 ms ±5 % |
| 1 | `test_ir_03_sirc` | 3,441,277 | SIRC12 repeated after 63.023 ms start to start, expected 45.000 ms ±5 % |
| 7 | `test_ir_03_sirc` | 3,531,310 | SIRC12 repeated after 64.824 ms start to start, expected 45.000 ms ±5 % |
| 712 (Samsung32 only) | `test_ir_02_samsung32` | 5,970,499 | SAMSUNG32 repeated after 113.645 ms start to start, expected 108.000 ms ±5 % |

No other violation in any run. Per seed: `TESTS=6 PASS=5 FAIL=1` for 2026, 1 and 7 (the SIRC test).

- Seed 1: NEC `E7 18 EE 11` + 2 repeats + `56 E7 61 9E` (18,039,615 cycles bit-exact); Samsung32
  `F2 F2 89 76` twice (period 107.5 ms) + `B3 B3 49 B6`; SIRC12 cmd 0x42 addr 0x12 twice, SIRC15, SIRC20;
  RC-5 addr 0xF cmd 0x22 twice + addr 0x10 cmd 0x65 (RC-5X).
- Seed 7: NEC `A5 5A 04 FB` + 2 repeats + `A5 87 4F B0`; Samsung32 `25 25 5F A0` twice + `B0 B0 BF 40`;
  SIRC12 cmd 0x47 addr 0x7 twice, SIRC15, SIRC20; RC-5 addr 0x14 cmd 0xF twice + addr 0x13 cmd 0x57.
- NEC period, every seed: 5,457,225 cycles = 109.1 ms (within 108 ms ±5 %); the frame is always
  67.5 ms because the inverse bytes fix the number of one bits.

### The Samsung32 prediction, tested directly (seed 712)

CHECKER_NOTES.md predicted that the Samsung32 period depends on the bytes. The period is
(16 + 8 leader + 64 + 2 per one bit + 1 stop + 72 gap + 1 start) units of 562.6 µs, so it is
111.39 ms with 22 one bits and 113.65 ms with 24. With custom, custom, data, ~data, the data pair
always has 8 one bits and the two custom bytes are equal in the test, so only custom `0xFF` (24
one bits) exceeds 113.4 ms. Seeds 2026, 1 and 7 do not draw it. The judge searched for the first seed
whose first Samsung32 custom byte is `0xFF` (`random.Random(s*10+2).randrange(256) == 0xFF`: s = 712)
and ran only that test:

```
IR_SEED=712 COCOTB_TEST_FILTER=test_ir_02_samsung32 ... (same command)
  decoded at cycle 288234: SAMSUNG32(b0=0xFF, b1=0xFF, b2=0x77, b3=0x88)
  decoded at cycle 5970499: SAMSUNG32(b0=0xFF, b1=0xFF, b2=0x77, b3=0x88)
  decoded at cycle 11652764: SAMSUNG32(b0=0x6F, b1=0x6F, b2=0x45, b3=0xBA)
    cycle 5970499: SAMSUNG32 repeated after 113.645 ms start to start, expected 108.000 ms +-5%
** TESTS=1 PASS=0 FAIL=1
```

So the Samsung32 test fails for about 1 in 256 random draws (custom byte `0xFF`, a common custom
code in practice), by 0.2 % over the window. Lockstep passed in that run too (same reasoning as above).

### Measured on the pins (all seeds)

Units 562.6 µs (NEC/Samsung32), 600.22 µs (SIRC), 889.2 µs (RC-5); carriers 1339/1350 cycles
(37.34 kHz, for a nominal 38 kHz: −1.7 %), 1250/1261 (40.0 kHz), 1389/1400 (36.0 kHz); 440 cycles
high (duty 33 %, 35 %, 32 %). All within the checker's tolerances.

## 2. Gate level

### Netlist provenance

- **Routed netlist: does not match current `src/`.** The only routed netlist published is the Tiny
  Tapeout CI release `layout-cb02e83` (`tt_um_plumb.v.gz`, the one `test/run_routed_equiv.sh` pins;
  still the latest release, `gh release list`). Since `cb02e83`, `git diff --stat cb02e83 HEAD -- src/`
  gives `src/PlumbCore.sv | 527 ++-`, `src/PlumbEthTxStep.sv | 596 +++` (the 10BASE-T serializer).
  `test/gate_level_netlist.v` does not exist and `PDK_ROOT` is not set, so the checker README's
  `GATES=yes` path could not run. As instructed, the gate-level run uses the Yosys-synthesized
  netlist of current `src/`.
- **Netlist used:** `build/yosys/tt_um_plumb_gates.v`, generated exactly as step [1/6] of
  `test/run_yosys_checks.sh` (the netlist `test/Makefile.gate` reads), from this branch's `src/`:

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

### Run 1: `IR_QUICK=1`, all tests: PASS

```
PLUMB_CAPTURE_DIR=$PWD/build/captures_gate_quick IR_QUICK=1 PYTHONPATH=$PWD/docs/blind-trial/checkers/ir_irmp \
  nix develop -c make -C test -f Makefile.gate SIM=verilator COCOTB_TEST_MODULES=test_blind_ir_irmp_checker \
    SIM_BUILD=sim_build_gate_o2 BUILD_ARGS="OPT_FAST=-O2 OPT_SLOW=-O1 OPT_GLOBAL=-O2"
```

```
PASS receiver self-test: 576 clean sequences, 25 faults detected
PASS batched harness self-check: UART ['0xa5', '0x3c']; 1979 cycles bit-exact against the Lean model (batched lockstep)
  decoded at cycle 288234: NEC(b0=0xE6, b1=0x19, b2=0x77, b3=0x88)
  decoded at cycle 5745459: NEC_REPEAT()
PASS nec: 2 frames decoded with no violation; 7107049 cycles bit-exact against the Lean model (batched lockstep)
  decoded at cycle 288234: SAMSUNG32(b0=0xFB, b1=0xFB, b2=0x6C, b3=0x93)
PASS samsung32: 1 frames decoded with no violation; 4557257 cycles bit-exact against the Lean model (batched lockstep)
  decoded at cycle 290116: SIRC12(cmd=0x10, addr=0x15)
PASS sirc: 1 frames decoded with no violation; 2007111 cycles bit-exact against the Lean model (batched lockstep)
  decoded at cycle 304572: RC5(toggle=0x0, addr=0x1C, cmd=0x1)
PASS rc5: 1 frames decoded with no violation; 2307111 cycles bit-exact against the Lean model (batched lockstep)
** TESTS=6 PASS=6 FAIL=0 SKIP=0     2963 s wall
```

`IR_QUICK=1` sends one frame per protocol (NEC: a frame and one repeat), so it exercises the NEC
repeat period but not the SIRC, Samsung32 or RC-5 repeats; that is why SIRC passes here.
Violations: none. The gate netlist ran at 4,800 to 8,300 simulated cycles per second here (the RTL
`-O2` build about 31,000), on a shared, loaded machine.

### Run 2: full test (not quick), seed 2026, one process per protocol test

The full run was practical, so it was made too: the four protocol tests in parallel, each on a copy of
the built gate model (`sim_build_gate_o2_<proto>`), with its own results file:

```
COCOTB_TEST_FILTER=test_ir_0N_<proto> COCOTB_RESULTS_FILE=build/logs/results_gate_<proto>.xml \
PLUMB_CAPTURE_DIR=$PWD/build/captures_gate_full PYTHONPATH=$PWD/docs/blind-trial/checkers/ir_irmp \
  nix develop -c make -C test -f Makefile.gate SIM=verilator COCOTB_TEST_MODULES=test_blind_ir_irmp_checker \
    SIM_BUILD=sim_build_gate_o2_<proto> BUILD_ARGS="OPT_FAST=-O2 OPT_SLOW=-O1 OPT_GLOBAL=-O2"
```

```
PASS nec: 4 frames decoded with no violation; 17864615 cycles bit-exact against the Lean model (batched lockstep)   2143 s
PASS samsung32: 3 frames decoded with no violation; 15132666 cycles bit-exact against the Lean model (batched lockstep)   2017 s
  sirc: 1 receiver violations:
    cycle 3441277: SIRC12 repeated after 63.023 ms start to start, expected 45.000 ms +-5%   FAIL   1723 s
PASS rc5: 3 frames decoded with no violation; 12454962 cycles bit-exact against the Lean model (batched lockstep)   1739 s
```

The gate level reproduces RTL exactly: same frames, same cycles, the same single violation (SIRC
repeat period, cycle 3,441,277), no other. The four gate-level pin captures are **byte-identical** to
the RTL captures of seed 2026 (`cmp` on each VCD), and so is the sigrok report on them.

## 3. Outside decoder (sigrok `ir_irmp`)

### Decoder and library versions

- `sigrok-cli` 0.8.0 (libsigrok 0.6.0) from `nix shell nixpkgs#sigrok-cli`; libsigrokdecode store
  path `/nix/store/8h0zcrjf…-libsigrokdecode-0.5.3-unstable-2024-10-01` (reports 0.6.0). Its
  `decoders/` tree is identical to libsigrokdecode commit `71f451443029322d57376214c330b518efd84f88`
  (2024-10-01): `diff -r` against the GitHub tarball of that commit (sha256 `a2fa2d66…7887`) differs
  only in the non-Python `edid/config`. So `decoders/ir_irmp/` **is** the pinned decoder (last
  changed in `8c44776`, 2021-12-26).
- **The IRMP library.** nixpkgs does build and ship `libirmp.so` (in the same store path's `lib/`), but
  the decoder loads it with `ctypes.cdll.LoadLibrary("libirmp.so")`, a bare name, and sigrok-cli
  does not find it there: unmodified, every run ends in
  `srd: LibraryError: ... libirmp.so: cannot open shared object file: No such file or directory`
  and no annotation. The judge therefore runs `sigrok-cli` with `LD_LIBRARY_PATH` pointing at a
  directory with `libirmp.so`, two ways:
  1. nixpkgs' own copy (`…-libsigrokdecode-0.5.3-unstable-2024-10-01/lib`);
  2. a `libirmp.so` the judge built from the pinned tarball's `irmp/` directory
     (`irmp-main-sharedlib.c`, which includes `irmp.c`; `gcc -O2 -shared -fPIC` with glib 2.90 and
     Python 3.14 headers, as `Makefile.am`'s `libirmp_la_SOURCES`; `irmp/` last changed in
     `7cfa9f7`, 2021-12-26). IRMP's sample rate is `F_INTERRUPTS` = 20 kHz; NEC, Samsung32, SIRCS
     and RC5 are enabled in `irmpconfig.h`.

  Both give byte-identical output on every capture (`cmp` of the full reports). The decoder and the
  library were read only by the judge.

### Method

`docs/blind-trial/ir_irmp/judge_sigrok_ir_irmp.py` (added by the judge):

```
IRMP_LIB_DIR=<dir with libirmp.so> nix shell nixpkgs#sigrok-cli -c \
  python3 -I docs/blind-trial/ir_irmp/judge_sigrok_ir_irmp.py build/captures_rtl_2026 2026
```

- Captures from `PLUMB_CAPTURE_DIR` (the checker's `write_vcd`, `test_blind_ir_irmp_<proto>.vcd`, one
  sample per 20 ns). They are 12 to 18 million cycles long, too long for `scripts/sigrok_check.py`'s
  per-cycle reader, so the script streams the VCD and keeps the changes of `ui7` and `uo4`.
- Only stretches with `ui_in[7] = 0`, as in `scripts/sigrok_check.py`. The checker feeds bytes in
  streaming mode, so each capture has exactly one long stretch (from lane enable to the end, 12.3 to
  17.9 million cycles); the short ones are during program loading (no IR).
- Channel: `uo_out[4]`, the demodulated pin, unaltered, written to a one-channel VCD (1 ns
  timescale), decoded with `sigrok-cli -I vcd:downsample=20 -P ir_irmp:ir=p.ir`: 50 MHz, one sample
  per chip cycle, a multiple of IRMP's 20 kHz (`rate_factor` 2500). Polarity: the decoder's default,
  active-low (low = mark), which is what `INTERFACE.md` declares. The carrier pin is not an input of
  this decoder.
- Expected frames: the checker's plans rebuilt with the same random draws, mapped to IRMP's own
  conventions from `irmp.c`: NEC address = byte0 | byte1 << 8, command = byte2; the NEC repeat code
  reported with the previous address/command and flag `repeat`; SAMSG32 address = custom | custom << 8,
  command = data | ~data << 8, a repeated frame flagged `repeat`; SIRCS command = the first 15 wire
  bits, address = wire bits 15 to 19 with (bits − 12) in the high byte, and a second identical frame
  within 80 ms is IRMP's SIRCS "auto repetition" and is skipped, not reported; RC5 address 5 bits,
  command 6 bits | 0x40 for RC-5X (S2 = 0), same toggle again flagged `repeat`.

### As recorded: the last NEC and Samsung32 frame are not reported

Seed 2026, RTL capture (seeds 1 and 7 the same way):

```
## test_blind_ir_irmp_nec.vcd: 1 stretch ... trailing idle as recorded [15.093] ms
ir_irmp-1: Protocol: NEC (2), Address 0x19e6, Command: 0x0077, Flags: -
ir_irmp-1: Protocol: NEC (2), Address 0x19e6, Command: 0x0077, Flags: repeat
ir_irmp-1: Protocol: NEC (2), Address 0x19e6, Command: 0x0077, Flags: repeat
                                          <- 4th frame (NEC 0x266a / 0x24) missing
## test_blind_ir_irmp_samsung32.vcd: trailing idle as recorded [15.026] ms
ir_irmp-1: Protocol: SAMSG32 (10), Address 0xfbfb, Command: 0x936c, Flags: -
ir_irmp-1: Protocol: SAMSG32 (10), Address 0xfbfb, Command: 0x936c, Flags: repeat
                                          <- 3rd frame (0x0a0a / 0x9867) missing
SIRC and RC-5: all frames, as expected (below).
```

Cause: IRMP completes a frame that ends in a stop bit only after `IRMP_TIMEOUT_TIME` = 15.5 ms of
darkness (`irmpprotocols.h`); the checker's test stops the trace 10 ms (`TAIL_GAP_US`) plus 5 ms after
the last edge, 15.03 to 15.47 ms (seeds 2026, 1, 7, 712). Measured: with the trailing idle extended by 0 ms the last frame is
missing; by 1, 2, 5 or 20 ms it is reported, with the expected fields. SIRC and RC-5 end on a bit
count, not a timeout, so their last frames are reported as recorded. The same 4th NEC frame **is**
reported in the as-recorded negative control below, only because that corruption makes bit 16 two
units shorter and the script keeps the total length, so the trailing idle grows by 1.1 ms.

### Judge's integration fix: trailing idle +5 ms (verbatim)

In `judge_sigrok_ir_irmp.py` (no other file):

```python
def pad(runs: Runs, ms: float) -> Runs:
    """Extend the trailing idle (space, pin high) by `ms` milliseconds; nothing else changes."""
    if not ms or not runs or runs[-1][0] != 1:
        return runs
    return runs[:-1] + [(1, runs[-1][1] + int(ms * 50_000))]
```

applied as `decode(pad(s, 5.0))`; the script prints both the as-recorded and the padded results.

Could it hide a failure? Only a pin change in the 5 ms after the trace ends, which nothing could
cause: the host had pushed nothing more, lane 0 was idle on an empty FIFO, and per `INTERFACE.md`
lane 1 plays space units (pin high) while idle. The last 15 ms of every capture already show that
level, bit-exact against the Lean model, and the checker requires the pin to stay in space then.
Every edge the decoder sees is the chip's. It does not change what IRMP accepts: it only lets the
decoder's own end-of-frame timeout expire, as it would on any real receiver after the key is
released.

### With the fix: every frame decodes to the expected protocol, address and command

Seed 2026 (RTL):

```
NEC (2),     Address 0x19e6, Command: 0x0077, Flags: -        NEC E6 19 77 88
NEC (2),     Address 0x19e6, Command: 0x0077, Flags: repeat   repeat code
NEC (2),     Address 0x19e6, Command: 0x0077, Flags: repeat   repeat code
NEC (2),     Address 0x266a, Command: 0x0024, Flags: -        NEC 6A 26 24 DB (extended address)
SAMSG32 (10), Address 0xfbfb, Command: 0x936c, Flags: -       FB FB 6C 93
SAMSG32 (10), Address 0xfbfb, Command: 0x936c, Flags: repeat  same frame, 111.4 ms later
SAMSG32 (10), Address 0x0a0a, Command: 0x9867, Flags: -       0A 0A 67 98
SIRCS (1),   Address 0x0000, Command: 0x0a90, Flags: -        SIRC12 cmd 0x10 addr 0x15 (2nd copy: IRMP auto-repetition, skipped)
SIRCS (1),   Address 0x0300, Command: 0x62c5, Flags: -        SIRC15 cmd 0x45 addr 0xC5
SIRCS (1),   Address 0x0805, Command: 0x4c86, Flags: -        SIRC20 cmd 0x06 addr 0x19 ext 0x2C
RC5 (7),     Address 0x001c, Command: 0x0001, Flags: -        RC-5 addr 0x1C cmd 0x01
RC5 (7),     Address 0x001c, Command: 0x0001, Flags: repeat   same toggle, 113 ms later
RC5 (7),     Address 0x0014, Command: 0x0063, Flags: -        RC-5X addr 0x14 cmd 0x63, toggle flipped
```

`decoded frames equal the expected frames: True` for all four protocols, for seeds 2026, 1 and 7
(RTL captures), for seed 712 Samsung32 (`0xffff`/`0x8877`, repeat, `0x6f6f`/`0xba45`), and for the
gate-level captures (below). Note that IRMP accepts the SIRC repetition at 63 ms as an ordinary
auto-repetition (its window is 80 ms): the SIRC period violation the checker reports is invisible to
this decoder.

### Negative controls (one corrupted bit per protocol): PASS

On the stretch with the first frame (as recorded and padded; both give the same verdict):

| Protocol | Corruption | Decoded |
| --- | --- | --- |
| NEC | bit 16 (command bit 0) space 3 → 1 unit (`84390 → 28130` cycles) | `ONKYO (56), Address 0x19e6, Command: 0x8876` (command/~command check fails, IRMP switches protocol), and the two repeats inherit it |
| Samsung32 | bit 16 space 1 → 3 units | `Command: 0x936d` instead of `0x936c`; the next, intact frame is then reported as a new frame (no `repeat`) |
| SIRC | bit 3 mark 1 → 2 units (`30011 → 60022` cycles) | `Command: 0x0a98` instead of `0x0a90`; the intact second copy is then a different code and is reported too |
| RC-5 | pin inverted for one whole bit time (bit 10, command bit 2), Manchester bit flipped, timing kept | `Command: 0x0009` instead of `0x0001` |

`negative control decoded differently or rejected: True` in every case and every capture.

Full reports (not committed; rerun the commands): `build/logs/sigrok_rtl{2026,1,7,712}_{nix,pinned}.txt`,
`build/logs/sigrok_gate_*`.

## Wall time

- Implementer (NOTES.md): start 2026-12-04 21:01:38 UTC, end 21:44:57 UTC, **43 min 19 s** of the
  4 h limit (NOTES.md says "about 45 minutes"). Lane 0 `blind_ir_irmp.pasm` 62/64 words, lane 1
  `blind_ir_irmp_mod.pasm` 44/64 words. Self-declared outcome: subset (the four protocol families).
- Judge's runs: RTL full run with lockstep, about 31 min per seed (`-O2` build about 4.5 min once);
  gate `IR_QUICK=1` 49 min plus the build; gate full, four tests in parallel, 36 min. The judge's
  session ran from 22:15 to about 23:45 UTC (about 1 h 30 min).

## Documentation gaps the implementer listed (NOTES.md, condensed)

1. Event-bus timing is not stated cycle by cycle (an `EVTOUT` on cycle c is visible to all lanes,
   the emitter included, on c+1 only); found in `System.lean`.
2. Which instructions leave `carry` unchanged is not stated (ALU `MOV/AND/OR/XOR/NOT`, `LDI`, jumps,
   `WAITEVT`, `EVTOUT`, `NOP` keep it); found in `ISA.lean`.
3. Host FIFO overflow (a push into a full FIFO is dropped) and the value of `HOST_RX` on an empty
   FIFO (stale head) are undocumented (`Fifo.lean`).
4. Assembler mnemonics and syntax (`JZ/JNZ/JC`, `HOST_RX/HOST_TX`, `READEVT/POLLEVT`, `WAITPIN_*`,
   `SETC 1`, optional operands, `.equ`) exist only in `plumb_asm.py`; the JMP row's "Note below"
   has no note.
5. No `CALL`/`RET` and no subroutine idiom; with four 8-bit registers this is the main size limit;
   splitting work across lanes with events is not described.
6. cfg mode replaces every lane's outputs on `uo_out` during every non-streamed host command (64
   cycles of readback on an idle-high line); after reset all outputs are 0, so an active-low output
   starts "active". Only a comment in `scripts/sigrok_check.py` says so.
7. Long protocols vs the lockstep harness: one blocking round trip per cycle; the implementer wrote
   a batched variant; no guidance on simulating millisecond protocols (about 10,000 cycles/s).
8. Multi-lane deliverables: the trial and the loader assume one program per protocol.
9. Theorem and test counts disagree between `docs/info.md`, `ARCHITECTURE.md` and README.
10. No `sigrok-cli` in the nix dev shell, so `make sigrok-check` cannot run there.

The judge adds one, found while judging: **11.** nixpkgs' sigrok-cli cannot run `ir_irmp` as
installed (the decoder `dlopen`s `libirmp.so` by bare name and does not find nixpkgs' copy); any
`sigrok-check` for IR needs `LD_LIBRARY_PATH` set, which nothing in the repo documents.

## Checker's notes (CHECKER_NOTES.md, condensed)

- **What it checks:** framing (a space > 8 ms ends a frame; ≥ 10 ms quiet at the end); protocol by
  leader; every mark and space ±5 % of nominal (NEC 562.5 µs units, Samsung32 4.5 + 4.5 ms leader,
  SIRC 600 µs units, RC-5 889 µs half-bits); exact bit counts; field checks (NEC and Samsung32
  command inverse; extended NEC address accepted; differing Samsung custom bytes noted, not failed;
  RC-5 S1 = 1, S2 = inverted command bit 6); decoded frames equal the sent ones, in order, nothing
  extra; repeat periods start to start ±5 % (NEC/Samsung32 108 ms, SIRC 45 ms, RC-5 113.778 ms);
  carrier only inside marks, every mark has carrier, starts and ends within one period of the mark,
  per-period ±10 % and per-burst mean ±5 % of 38/40/36 kHz, duty 20 to 50 %; every cycle in lockstep
  with `plumb-golden` (batched, validated on `uart_tx.pasm`).
- **Tolerances:** ±5 % on durations (catches a missing or extra unit, allows 560 vs 562.5 µs
  nominals); carrier ±5 % mean for TSOP band-pass receivers; duty per SB-Projects (1/4 to 1/3).
- **Self-test:** 576 clean sequences decode exactly (6 transmitter variants), 25 single faults all
  detected; `dryrun_plan.py` predicted the SIRC repeat at about 63 ms, which is what the chip did.
- **Subset assessment:** NEC, Samsung32, SIRC and RC-5 are the four most widespread consumer IR
  families and cover all three line codes (pulse distance, pulse width, bi-phase) and 36/38/40 kHz;
  a legitimate "representative" subset, to be labelled **subset**. Not covered: RC-6/RC-6A,
  Kaseikyo, JVC, Denon, RECS80, NEC16/42, Samsung48, LG, Apple, Nokia, Grundig, B&O, RCMM, Nubert...
- **Predicted non-conformances:** SIRC repeat at 45 ms cannot be met with a 73-unit minimum gap
  (confirmed: 63.0 to 64.8 ms); Samsung32 108 ms period missed for custom bytes with many one bits
  (confirmed, and narrowed: only custom `0xFF` with equal custom bytes, 113.645 ms); NEC period always
  in tolerance (confirmed, 109.1 ms); NEC carrier 37.34 kHz within ±5 % of 38 kHz (confirmed).
- **Sources:** SB-Projects (NEC, SIRC, RC-5), the Linux kernel RC protocol documentation, public
  Samsung32 descriptions; the µPD6121 datasheet and TSOP datasheets from general knowledge, not reread.

## Judge's notes

- Files added by the judge: this file and `docs/blind-trial/ir_irmp/judge_sigrok_ir_irmp.py`. The
  implementer's firmware and the checker's model, test and plans are untouched; no harness fix was
  needed for criteria 1 and 2. The only integration fixes are in the judge's own sigrok step:
  `LD_LIBRARY_PATH` for `libirmp.so` (an environment setting, which cannot change a decode) and the
  5 ms trailing idle (above), both shown verbatim.
- The checker's test is stricter than IRMP: IRMP takes the 63 ms SIRC repetition as normal, and the
  checker does not. The judge applies RULES.md's criterion 1 to the checker's test, so the SIRC
  repetition is outside the subset even though the oracle decoder accepts it.
- Build products (`build/`, `test/sim_build*`) and full logs are not committed; the commands above
  regenerate them.
