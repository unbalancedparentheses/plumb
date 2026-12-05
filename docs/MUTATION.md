# Mutation testing of the RTL

The lockstep tests compare the pins with the Lean golden model on every cycle. That only
proves something about the RTL paths the tests actually exercise. Mutation testing
measures how much of the RTL that is: it plants one small bug at a time in `src/*.sv`,
runs the suite, and counts how many bugs the suite catches.

```bash
nix develop -c python3 scripts/mutants.py run -n 200 --seed 2026 -j 6 --fuzz 30000
nix develop -c python3 scripts/mutants.py classify -j 2 --witness 'test_2[2-8]_'
nix develop -c python3 scripts/mutants.py report     # build/mutants/report.md
```

## Method

**Operators.** Each mutant makes one textual change at one site in the generated
`src/*.sv`. Declarations, `ifdef FORMAL` blocks and loop bookkeeping are skipped:

| Operator | Change | Sites (`fa2f11b`) |
|---|---|---:|
| `const-lsb` | flip the low bit of a sized decimal literal (`2'd2` → `2'd3`) | 1,617 |
| `eq->ne` | `) == (` → `) != (` | 1,286 |
| `and->or` | `) & (` → `) \| (` | 243 |
| `add->sub` | `) + (` → `) - (` | 54 |
| `or->and` | `) \| (` → `) & (` | 44 |
| `drop-not` | `~(` → `(` | 29 |
| `xor->or` | `) ^ (` → `) \| (` | 28 |
| `sub->add` | `) - (` → `) + (` | 21 |
| `ne->eq` | `) != (` → `) == (` | 0 |
| | | **3,322** |

By file: `PlumbLaneStep` 1,588, `PlumbEthTxStep` 688, `PlumbPinXbar` 480,
`PlumbCodecStep` 264, `PlumbCore` 209, `PlumbRxFifo` 90, `PlumbEventXbar` 3. Sites are
enumerated in a fixed order, so a mutant id always names the same bug for a given `src/`.

**Sample.** `-n N --seed S` draws N sites, stratified by file: each file gets a share
proportional to its site count, and at least 3.

**Kill.** A mutant is killed if a cocotb test fails or times out (Verilator, Lean lockstep
on). With `--fuzz CYCLES` it is also killed if `test/run_fuzz_100k.sh`, run on the mutated
`src/`, diverges from Lean within CYCLES random-program cycles. A mutant that does not
compile is invalid and does not count.

**Classifying survivors** (`mutants.py classify`). A survivor is either *equivalent* (no
input sequence from reset changes `uo_out`, `uio_out` or `uio_oe`) or a *gap* in the
tests. The checks run in this order:

1. `comb`: every module except `PlumbCore` is combinational. A Yosys `miter -equiv` of the
   original and the mutated module, then `sat -prove-asserts`. UNSAT means equivalent. A
   satisfying assignment only shows that the module output can differ. The mutant may
   still be equivalent at the pins, so the later checks decide.
2. `test` (`--witness FILTER`): the cocotb tests matching FILTER run on `src/` and on the
   mutant. If they pass on `src/` and fail on the mutant, they are a concrete input
   sequence from reset that tells the two apart, checked against Lean. The mutant is a gap
   that those tests close.
3. `seqmod`: applies to the step modules (`PlumbCodecStep`, `PlumbRxFifo`, `PlumbLaneStep`,
   `PlumbEthTxStep`). `PlumbCore` only ever loads each module's state register with its
   reset value, with the module's `next_state`, or with its own value. A wrapper does the
   same for the original and the mutated module side by side, with every module input
   left free. It asserts that the state bits `PlumbCore` reads, and every other module
   output, stay equal. SymbiYosys `abc pdr` either proves it, in which case the mutant is
   equivalent at the pins (the free inputs over-approximate the chip), or it decides
   nothing.
4. `bmc`: a chip-level miter of two `PlumbCore` copies (original and mutant) with shared
   inputs, asserting that `uo_out/uio_out/uio_oe` are equal. The reset cycle loads the
   same arbitrary IMEM, lane enables, crossbars, readback lane, stream flag, serializer
   configuration and host RX FIFO contents into both copies. These are the states the SPI
   loader can reach; the FIFO is constrained to what pushes produce. Yosys `sat -seq 6`
   then searches every six-cycle input sequence. A counterexample is written out as a JSON
   trace and replayed from a real reset by `test/test_replay.py`, which loads the
   configuration over SPI and runs in lockstep with Lean. The trace must pass on `src/`
   and fail on the mutant.
5. `induct`: `equiv_make` pairs the register bits of the two chips by name, and
   `equiv_induct -seq 1` is iterated. Pairs that fail are blacklisted and the proof is
   redone until it reaches a fixpoint. A single `equiv_induct` assumes every pair holds,
   so it is only sound once no pair is left unproven.

A survivor that none of these decides is *unknown*. The score is reported over
non-equivalent mutants: killed / (valid − equivalent).

## Base commits

- **First sample:** 100 mutants, seed 1, `src/` at `1b22d0e`, before the 10BASE-T
  serializer. The classifier and the first four tests were developed on this sample.
- **Fresh sample:** 200 mutants, seed 2026, `src/` at `fa2f11b` (`main` with
  `PlumbEthTxStep`). It was run with the suite as it stood after the first sample, plus the
  30,000-cycle fuzzer. Only 6 of its sites overlap the first sample.
- **This branch** is rebased on `f862c6b`, which adds the load-time checker
  (`PlumbVerifier`) and regenerates `PlumbLaneStep`, `PlumbPinXbar` and `PlumbCore`, so the
  site ids above no longer name the same lines on it. The checker's `test_21_onchip_load_checker`
  shifted the mutation tests up by one: they are now `test_22`–`test_28`. In the first
  sample the same tests were called `test_20`–`test_23`. `mutants.py` adds `PlumbVerifier.sv`
  to the mutated files, and the `bmc` harness and `test_replay.py` turn on the checker's debug
  override, so arbitrary loaded programs still run.

## Results

| Sample | Suite | Killed | Equivalent | Score (non-equivalent) |
|---|---|---:|---:|---:|
| first, `1b22d0e` | cocotb suite only (earlier run) | 61/100 | | 61% of all |
| first | suite + fuzzer | 66/100 | 8 | 66/92 = 72% |
| first | + `test_22`–`test_25` | 92/100 | 8 | 92/92 = 100% (overfit) |
| fresh, `fa2f11b` | suite with `test_22`–`test_25` + fuzzer | 164/200 | 21 | **164/179 = 91.6%** |
| fresh | + `test_26`–`test_28` and extended `test_22`/`test_25` | 179/200 | 21 | 179/179 = 100% (overfit) |

In the first sample's fuzz run the suite killed 63 and the fuzzer 3 more (an earlier
suite-only run had killed 61); on the fresh sample the fuzzer added none. On the fresh sample, 39 mutants were killed *only* by `test_22`–`test_25`. Without
them the suite would have scored 125/179 = 70%, close to the 72% of the first sample.

### First sample: the 34 survivors

`classify` (with `--witness 'test_2[0-3]_'`, the tests' names at the time) on `1b22d0e`:
**8 equivalent, 26 gaps, 0 unknown.**

- Equivalent (8): 7 proved by `comb`, where the mutated mux arm is unreachable or selects
  the same value. The eighth is `m02319`, which makes `EVTOUT` set `hostTxVld` (bit 71 of
  the lane state). At `1b22d0e` nothing read that bit, and `induct` proves the outputs equal:
  4,914 register pairs are inductive, and the four `lane*_st[71]` bits are the only unpaired
  ones. Since the serializer (`fa2f11b`) reads `hostTxVld`, the same kind of mutant is a real
  bug. `test_27` now catches it (see the fresh sample).
- Gaps (26): 2 found by `bmc` and confirmed by replay from reset (`m01430` XOR source
  select; `m00535` the `CRC_RAW` response). The other 24 were witnessed by the new tests;
  `bmc` timed out on them under load or needed more than six cycles. They fall into four
  behaviours:
  - **Register and pin selects (17 mutants, `PlumbLaneStep`).** The generated RTL has a
    separate select mux for every operand of every opcode variant: SHL/SHR carry, OUTBIT
    and INBIT in all four modes, SUB, CMPLT, OR and XOR. The shipped programs use only a
    few `(rd, rs)` pairs per opcode, and chained operations often erased a wrong value
    before it reached a pin. `test_22_operand_select_matrix` runs every opcode variant
    with every `rd × rs` pair, and every pin index for OUTBIT, INBIT and WAITPIN. It writes
    the result to the pins with `WRITE_PINS` right after each operation.
  - **Codec response under contention (5 mutants, `PlumbCodecStep` lines 492 and 616).**
    When two lanes use the codec in the same cycle, every lane receives the winner's
    response. A losing lane's `CRC_LO`/`CRC_HI` read therefore returns the CRC bytes that
    the winning `FEED` or `CRC_RAW` just produced. This matches `Spec/System.lean`, where
    `codecResp` goes to all lanes. No test had two lanes on the codec at once.
    `test_25_codec_contention_shared_response` covers it.
  - **Codec modes and read ports (3 mutants).** These are the plain-CRC `FEED` hold
    (`skipCrc`), and the `CRC_LO` and `CRC_B2` reads into each destination register.
    `test_23_codec_mode_matrix` covers them: all 16 modes, CRC-32 plain and Manchester,
    `CRC_RAW`, and every read port into every `rd`.
  - **Host RX FIFO overflow (1 mutant, `PlumbRxFifo` line 98).** No test pushed a fifth
    byte into a full FIFO. `test_24_host_rx_fifo_overflow` does this at every pointer
    offset and checks that the fifth byte is dropped.

### Fresh sample: the 36 survivors

`classify --witness 'test_2[1-7]_'` (the names before the rebase) on `fa2f11b`: **21 equivalent, 15 gaps, 0 unknown.**

- **Equivalent (21):** 17 by `comb`. The generated RTL repeats each condition once per
  use, and many copies sit in mux arms that cannot be selected. The other 4 are serializer
  mutants proved by `seqmod`; `comb` and `induct` cannot prove them, because the state does
  differ but only in bits nobody reads:
  - `m01066`: wrong `wantData` in a branch that needs `holdV = 0` during the preamble,
    which never happens;
  - `m01214`: the holding register is overwritten while it is empty;
  - `m01269` and `m01347`: `byteN` is counted wrongly during the data phase, where it is
    not used.
- **Gaps (15), each now killed by a test that passes on `src/`:**
  - **Serializer, back-to-back frames (2, `test_26_eth_serializer_back_to_back_frames`).**
    `m00887` does not reset the CRC when a frame starts on the cycle the inter-frame gap
    ends; `m01523` makes the gap one byte short. `test_20` sends a single frame. The new
    test hands over the second frame's first byte during the first frame's gap, then
    decodes both frames from the pins and checks each FCS.
  - **Serializer configurations and timing (8, `test_27_eth_serializer_config_matrix`).**
    The 10 Mbit/s demo uses one configuration: FCS on, lane 0, override lane 0, half-bits
    of 3 and 2. The new test covers FCS off, override lanes 1–3 (`m03153`, `m03191`: the
    TX pair of override lane 1), source lanes 1–3 and two sources in the same cycle, other
    half-bit lengths, configuration traffic in the middle of a frame (freeze, `0x9`
    rewrite, soft reset, `en = 0`), a byte handed over while the FCS is on the wire
    (`m01362`), and a lane that hands over a byte every three cycles, so that one arrives
    on the very cycle a byte is consumed (`m01276`). A source lane also loops over every
    opcode except `HOST_TX`. `m02826`, `m03000` and `m03015` make OUTBIT, WAITR and WAITEVT
    set `hostTxVld`, so the serializer started a frame from a stale byte.
  - **Codec `lastOut` (1, `m00611`, extended `test_25`).** The codec keeps the last output
    bit and returns it as `outBit` for commands that produce none. A lane only sees that
    under contention: lane 0 FEEDs, then reads `CRC_LO`, while lane 1 issues `CRC_RAW` and
    gets lane 0's response as its carry.
  - **Register selects with zero and all-ones values (3, extended `test_22`).** `m01934`
    (OUTBIT source), `m02070` (DEC borrow) and `m02572` (INC carry) read the wrong
    register, but `_REG_VALS` had equal low/high bits in the two registers and no `0x00` or
    `0xFF`. `test_22` now repeats every unit with two more register files,
    `(00, 00, FF, FF)` and `(00, FF, 00, FF)`. Across the three files, every pair of
    registers differs in every bit.
  - **Disabled lanes and reset (2, `test_28_disabled_lanes_stay_idle`).** `m03134` lets
    lane 1 run while it is disabled. `m03266` resets FIFO 1 to a nonzero head, which
    `HOST_RX` on an empty FIFO returns. No test loaded a program into a disabled lane, or
    read an empty FIFO right after reset.

No RTL/spec disagreement was found. Every new test passes on the original RTL in
lockstep with Lean on every cycle.

## Remaining gaps

None in either sample: every non-equivalent mutant is killed by the current suite. That
says nothing about the 3,122 sites outside the two samples. The 91.6% on the fresh sample
is the honest estimate for the suite as it was before the fresh run, and the next fresh
sample will measure `test_26`–`test_28`. Areas where the fresh sample found gaps
(serializer configurations, contention, value-dependent selects) are where unsampled
sites most likely remain.

## Limits

- A sample is only a sample: 200 of 3,322 sites. The tests added after a sample was run
  were written against that sample's survivors, so the 100% rows are overfit.
- `bmc` searches 6 cycles from any loader state. Bugs that take longer to reach the pins
  (serializer frames, FIFO overflow) are decided by `seqmod`, by a test, or not at all.
  Under heavy machine load `bmc` timed out on most survivors of the first sample, and the
  witness tests decided them.
- `seqmod` frees all of a module's inputs. It can prove equivalence, but its failures
  decide nothing.
- `const-lsb` dominates the site count, because the generated RTL is mostly comparisons
  with constants.
