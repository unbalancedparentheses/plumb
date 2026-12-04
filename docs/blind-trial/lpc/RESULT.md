# Blind trial, lpc: judge's result

Judge run on 2026-12-04, branch `blind/lpc-judge` = `origin/main` (`fa2f11b`) + `origin/blind/lpc`
(`a703ec4`, PR #32) + `origin/blind/lpc-checker` (`f9d6542`, PR #36), merged without conflicts.
`src/` is identical to main's. Toolchain: `nix develop` (Verilator 5.054, cocotb 2.1.0, Yosys 0.71),
`plumb-golden` built with `nix develop -c lake build plumb-golden` before the runs (lockstep is ON
in every run below).

## Outcome: does not fit (as RULES.md is written): criterion 3 cannot be met by the oracle

| Criterion | Result |
| --- | --- |
| 1. RTL, Verilator, Lean lockstep | **PASS** after one harness fix in the checker's test (below); **FAIL** unmodified |
| 2. Gate level | **PASS** (with the same fix) on the Yosys gate netlist synthesized from current `src/`; the routed netlist does not match current `src/` and was not simulated |
| 3. Outside decoder (`sigrok-cli`, `lpc`) | **FAIL**: the pinned decoder does not decode spec-conformant LPC cycles to the right frames, Plumb's or a textbook one. Negative control: decoded differently (PASS). |

RULES.md awards **full** or **subset** only when all three criteria pass. Criteria 1 and 2 pass on
the implementer's declared subset; criterion 3 does not, and the reason is the oracle, not the
firmware: the pinned `lpc` decoder is one LPC clock late on *every* cycle (it takes the first
clock after LFRAME# rises, the CYCTYPE clock, as START), decodes every cycle with the read field
order, ignores SYNC wait states, and raises a Python exception (`negative shift count`) whenever
the misaligned "cycle type" is not I/O or memory. A textbook waveform built from the spec
(Fig. 2 field order, free-running clock, nothing from Plumb) is mis-decoded in the same way, and
Plumb's first two directed cycles decode **byte-for-byte identically** to the textbook waveforms
of the same cycles. No LPC host that follows the spec can pass criterion 3 with this decoder.

"Does not fit" in RULES.md is meant for a protocol that does not fit the chip; that is not the
case here, and this result should not be read that way. If the maintainers accept "decoded
identically to a spec reference waveform by the pinned decoder" in place of "decoded to the
expected frames", the outcome would be **subset**, with the subset below. That is a rules
decision, so this file records the outcome under the rules as written.

**The subset** (the implementer's NOTES.md and INTERFACE.md, confirmed by the checker's run):
host-initiated target I/O read/write (16-bit address) and memory read/write (32-bit address),
1 byte each; SYNC ready, short wait, long wait (no limit), error (read data still transferred);
both turn-arounds; abort (4 clocks LFRAME# low, LAD 1111 driven on the 4th) on the 3rd undefined
SYNC clock. Not covered: DMA (which Table 3 makes mandatory for a full host, per the checker),
bus master, firmware memory cycles, LDRQ#, SERIRQ, CLKRUN#, LPCPD#, LRESET# assertion. LCLK is a
gated pulse train, one 20 ns high pulse per LPC clock, at most 8.3 MHz, stopped low between
cycles, not the free-running 33 MHz clock. Two lanes (2 and 3) and external pulls (LCLK pull-down)
are needed.

## 1. RTL (Verilator, Lean lockstep)

### Unmodified checker: FAIL

```
nix develop -c lake build plumb-golden
PLUMB_CAPTURE_DIR=$PWD/build/captures_rtl nix develop -c make -C docs/blind-trial/checkers/lpc test
```

```
Lean lockstep: ON
[0] W io 0x0080 <- 0xa5 ... -> ok
[1] R io 0x0080 ... -> ok
[2] W io 0xffff <- 0x00 ... delay=5) -> ok
[3] R io 0xffff ... delay=5) -> ok
[4] R io 0x0000 plan(waits=8 short ...) -> ok
[5] W mem 0xffffffff <- 0xff plan(waits=0 ...) -> ['W mem 0xffffffff <- 0xff: the cycle did not finish on the wire (peripheral state addr, 0 cycles logged)']
** test_blind_lpc_checker.test_lpc_directed   FAIL
test_lpc_random: [0] R io 0x51c9 plan(waits=20 long ...) -> ok
                 [1] R mem 0xc0433cbd plan(waits=0 ...) -> ['R mem 0xc0433cbd: the cycle did not finish on the wire (peripheral state addr, 0 cycles logged)']
** test_blind_lpc_checker.test_lpc_random     FAIL
** TESTS=2 PASS=0 FAIL=2
```

No lockstep divergence and no protocol violation was reported; every I/O cycle passed. Both
failures are the first memory cycle of each test, the only requests longer than the 4-byte
host RX FIFO.

**Cause: a harness bug in the checker's test.** For a 5- or 6-byte request `run_cycle` pushes 4
bytes, calls `wait_stall()` ("run until LCLK has not risen for 60 cycles (lane 2 is waiting for a
byte)"), then pushes the rest. `wait_stall` measured from `last_rise`, which still held the
previous cycle's last LCLK rise, so it returned after one tick, before the new cycle had started.
The pin capture shows it (chip cycles of the directed test): cfg mode 11216-11471 (4 pushes, 64
cycles each), lanes running for 2 cycles, cfg mode again 11474-11601 (the 2 remaining pushes),
while the FIFO was still full. INTERFACE.md says a push to a full FIFO is lost and the host must
push the rest only after the lane has popped some. The two bytes were lost; the firmware then
did exactly what INTERFACE.md says it does when bytes are missing: START, CYCTYPE `0110` and the 6
address nibbles it had, then LCLK stopped low waiting for the next byte, forever. The checker's
own `selftest_bench.py` did not catch this because its fake chip pops a FIFO byte on every
running cycle.

### Fix applied by the judge (verbatim)

`docs/blind-trial/checkers/lpc/test_blind_lpc_checker.py`, `LpcBench.wait_stall`:

```diff
     async def wait_stall(self, limit: int = 3000) -> None:
         """Run until LCLK has not risen for 60 cycles (the lane waits for a byte)."""
+        t0 = self.h.cycle  # judge fix: wait for this cycle's first LCLK rise, not the last cycle's
         for _ in range(limit):
             await self.tick(0)
-            if self.h.cycle - self.last_rise >= 60:
+            if self.last_rise >= t0 and self.h.cycle - self.last_rise >= 60:
                 return
```

Could it hide a real failure? No check, model, plan, scoreboard or expected value changed; only
when the test pushes bytes 5 and 6, now as CHECKER_NOTES.md and INTERFACE.md describe. If the
firmware never started a cycle, `wait_stall` still returns after 3000 ticks, and the cycle would
be reported as not finished, as before. `make selftest` still passes with the fix (model self-test,
20 injected faults caught, bench directed/random PASS, 3 bench negative controls fail the test as
they should).

### With the fix: PASS

```
PLUMB_CAPTURE_DIR=$PWD/build/captures_rtl nix develop -c make -C docs/blind-trial/checkers/lpc test
```

```
Lean lockstep: ON
PASS: 21 LPC cycles, 395 LPC clocks, 23760 chip cycles, no protocol violation, Lean lockstep on
PASS: 48 LPC cycles, 884 LPC clocks, 44912 chip cycles, no protocol violation, Lean lockstep on
** test_blind_lpc_checker.test_lpc_directed   PASS
** test_blind_lpc_checker.test_lpc_random     PASS
** TESTS=2 PASS=2 FAIL=0 SKIP=0
```

Violations reported by the checker: **none** (all 27 rules, `[spec]` and `[iface]`, are on by
default). Every result matched the scoreboard: ready, error SYNC (data still returned on reads,
write not stored by this target), no response and reserved SYNC `0011`/`1100` (status `0x0C`,
data `0x0F` or the reserved nibble), 8 short waits, 20 and 25 long waits, target reaction delays
1 to 5 cycles. Extra seeds (not required): `LPC_SEED=1, 2, 3` each `TESTS=2 PASS=2` (48 random
cycles each, 890 / 800 / 819 LPC clocks), no violation, lockstep on.

## 2. Gate level

### Netlist provenance

- **Routed netlist: does not match current `src/`.** The only routed netlist published is the
  Tiny Tapeout CI release `layout-cb02e83` (`tt_um_plumb.v.gz`, the one
  `test/run_routed_equiv.sh` pins). Since `cb02e83`, `src/` has changed:
  `git diff --stat cb02e83 HEAD -- src/` gives `src/PlumbCore.sv | 527 ++-` and
  `src/PlumbEthTxStep.sv | 596 +++` (the 10BASE-T serializer, `6a10754`). The GDS workflow runs
  for later main commits were still `in_progress` when this was judged, with no newer release.
  `test/gate_level_netlist.v` does not exist in the repo and `PDK_ROOT` is not set, so the
  checker's `test-gl` (`GATES=yes`) target could not run. Per the judging instructions, this is
  recorded and the gate-level run uses the synthesized netlist of current `src/`.
- **Netlist used:** `build/yosys/tt_um_plumb_gates.v`, generated exactly as step [1/6] of
  `test/run_yosys_checks.sh` (the netlist `make gate-sim` / `test/Makefile.gate` reads), from the
  `src/` of this branch (identical to `origin/main` `fa2f11b`):

  ```
  nix develop -c yosys -p "read_verilog -sv src/PlumbPinXbar.sv src/PlumbEventXbar.sv \
    src/PlumbCodecStep.sv src/PlumbRxFifo.sv src/PlumbEthTxStep.sv src/PlumbLaneStep.sv \
    src/PlumbCore.sv src/tt_um_plumb.sv; hierarchy -check -top tt_um_plumb; \
    synth -top tt_um_plumb; stat -top tt_um_plumb; write_verilog -noattr build/yosys/tt_um_plumb_gates.v"
  ```

  Yosys 0.71; 32,131 cells (generic Yosys cells, `simcells.v`); sha256
  `b2382648dfc2c513ef51993b3fae80915d11cc588cd93769459e0e5701caf60c`. `test/Makefile.gate`
  simulates it with Verilator `--x-initial unique --x-assign unique` (random power-up flop
  state). This is a synthesized gate netlist, not the IHP-mapped, placed and routed one.

### Run: PASS

```
PLUMB_CAPTURE_DIR=$PWD/build/captures_gate nix develop -c make -C docs/blind-trial/checkers/lpc test-gate
```

```
Lean lockstep: ON
[5] W mem 0xffffffff <- 0xff plan(waits=0 ...) -> ok
...
PASS: 21 LPC cycles, 395 LPC clocks, 23760 chip cycles, no protocol violation, Lean lockstep on
PASS: 48 LPC cycles, 884 LPC clocks, 44912 chip cycles, no protocol violation, Lean lockstep on
** test_blind_lpc_checker.test_lpc_directed   PASS
** test_blind_lpc_checker.test_lpc_random     PASS
** TESTS=2 PASS=2 FAIL=0 SKIP=0
```

Violations: none. The gate-level pin captures are byte-identical to the RTL ones (`cmp` on both
VCDs), and the sigrok output on them is identical too.

## 3. Outside decoder (sigrok)

- `sigrok-cli` 0.8.0 from `nix shell nixpkgs#sigrok-cli`; libsigrokdecode store path
  `libsigrokdecode-0.5.3-unstable-2024-10-01`. Its `decoders/` tree is identical to libsigrokdecode
  commit `71f451443029322d57376214c330b518efd84f88` (checked with `diff -r` against a clone at that
  commit; the only difference is the non-Python `edid/config` file). So the decoder used **is** the
  pinned one; `decoders/lpc/pd.py` was last changed in `190b74d` (2020).
- Capture: `PLUMB_CAPTURE_DIR` with `test/pin_capture.py`. The checker's test drives the chip
  through `LockstepHarness.step` (and calls `h.close()`), so the capture hook works; files
  `test_lpc_directed.vcd` and `test_lpc_random.vcd` from the fixed RTL run.
- Script: `docs/blind-trial/lpc/judge_sigrok_lpc.py` (added by the judge), following
  `scripts/sigrok_check.py`: only `ui7 = 0` stretches, one sample per chip cycle,
  `-I vcd:downsample=20`. Channels: LAD0-3 = `uio0-3`, LCLK = `uio4`, LFRAME# = `uio5`,
  LRESET# = `uio6`, the resolved pad levels (chip output where `uio_oe = 1`, else the checker's
  target or pull level). No open-drain transform: LPC is tri-state with pull-ups, and the pulls are
  already in the capture. The waveform was not altered.
- `python3 -I docs/blind-trial/lpc/judge_sigrok_lpc.py build/captures_rtl`

### What the decoder reports

Directed cycle 0, `W io 0x0080 <- 0xA5`. LAD on each LCLK rise (S = LFRAME# low), from the capture:
`S0 2 0 0 8 0 5 A F F 0 F F`, which is START, CYCTYPE I/O write, ADDR 0080, DATA A5 (LSN first),
TAR, SYNC ready, TAR: correct per the spec and per the checker. The decoder:

```
lpc-1: Grant for bus master 0        <- the CYCTYPE nibble 0010 read as START
lpc-1: Cycle type: I/O read          <- ADDR nibble 0
lpc-1: Address: 0x0805               <- ADDR nibbles 1-3 and DATA LSN
lpc-1: TAR, cycle 0: 1010 (expected 1111)
lpc-1: TAR, cycle 1: 1111
lpc-1: SYNC, cycle 0: 1111 (reserved value)
lpc-1: DATA: 0xf0
lpc-1: TAR, cycle 0: 1111
```

Directed cycle 1, `R io 0x0080 -> 0xA5` (`S0 0 0 0 8 0 F F 0 5 A F F`): "Start of cycle for a
target", "I/O read", "Address: 0x080f", "SYNC 0101", "DATA: 0xfa".

Across both captures: 107 run segments with LCLK edges; no segment decodes to its expected cycle
(no decoded address equals the address of its cycle; the one value that coincides, `0x0000`, is
a fragment of the memory cycle at `0x00000000` reported as an I/O read);
47 of them end in the decoder exception (`ValueError: negative shift count` in `handle_get_addr`,
when the shifted "cycle type" is not I/O or memory, e.g. every write to `0xFFFF`, every memory
cycle). Memory cycles are split over two run segments, because the test enters cfg mode mid-cycle to push
bytes 5 and 6 (LCLK is stopped low meanwhile), and the decoder restarts in each segment; that
does not change the conclusion, since the I/O cycles, each in one segment, are already
mis-decoded. One thing the decoder does get right: aborts. After an abort it reports
"Stop/abort (end of a cycle for a target)", because the abort nibble is 1111 on every clock and the
one-clock shift does not change it. Full output: `build/lpc_sigrok_rtl.txt` (not committed; rerun
the command above).

### Reference control: the decoder on a textbook waveform

The script also decodes two waveforms it builds from the spec alone (Fig. 2 field order, a
free-running clock, LFRAME# low only on the START clock, LAD changing on the falling edge) for the
same two cycles. The decoder reports exactly the lines above for them, and the script checks:

```
## Directed cycles 0 and 1 decoded exactly like the textbook waveforms: True
```

The cause is in `decoders/lpc/pd.py`: in state `IDLE`, the rising edge with LFRAME# low only moves
to `GET START` and does not read LAD; `GET START` then reads the *next* edge's LAD as START and
leaves on the first edge with LFRAME# high, which is the CYCTYPE clock. Holding LFRAME# low longer
does not help (it is always the first LFRAME#-high clock that is taken as START). The decoder also
has one state sequence, ADDR, TAR, one SYNC clock, DATA, TAR (the read order), and its own source
says `TODO: Only memory read/write is currently supported/tested`. So the gated LCLK is **not**
what confuses it: a free-running clock is decoded the same way.

### Negative control: PASS

LAD1 inverted for one LPC clock (samples 68-87 of the first segment, from the falling edge before
the 5th rise to that rise: ADDR nibble 3 of directed cycle 0). The decode changes from
`Address: 0x0805` to `Address: 0x0a05`; the script reports `decoded differently: True`.

## Implementer

- Wall time (NOTES.md): start 2026-12-04 21:01:09 UTC, end 21:28:34 UTC, **27 min 25 s** of the 4 h
  limit.
- Programs: lane 2 `blind_lpc.pasm` 60/64 words, lane 3 `blind_lpc_clk.pasm` 63/64 words.
- Self-declared outcome: subset (as above).

### Documentation gaps the implementer listed (NOTES.md, condensed)

1. cfg mode forces every `uio_oe` to 0 and replaces `uo_out` with the readback byte; ISA.md says
   only the latter (the former is in `chipOutputs`, `System.lean`). Any output, a clock included,
   glitches when the host reads; hence the LCLK pull-down and "enter cfg only while LCLK is low".
2. The host reads results only in cfg mode (pausing all lanes); one 8-bit `hostTx` per lane, no
   queue, `hostTxVld` not visible to the host, so a "busy" value convention was needed.
3. The host RX FIFO silently drops a push when full, and the fill level is not visible; ISA.md
   says "4-deep circular FIFO" but not the overflow behaviour. (This is the behaviour that tripped
   the checker's harness above.)
4. Inter-lane event timing is undocumented (visible to other lanes the next cycle, seen by the
   emitter too); `WAITEVT` mode 0 does not record which bit woke it; `EVTOUT` takes only an
   immediate, so codes need a 2-cycle event plus `READEVT`.
5. Pin crossbar details only in Lean (physical numbering for command `0x4`; command `0x3` routes
   value and output enable together). info.md says "any of the 24 digital pins"; it is 16 in, 16 out.
6. One lane = 4 outputs is the real limit for parallel buses; nothing documents splitting a
   protocol over two lanes; the assembler and `verify_asm_match.py` assume one file per lane.
7. `SHLC`/`SHRC` read like an 8-bit rotate; Lean does a 9-bit rotate through carry.
8. Assembler syntax undocumented (`.equ NAME VALUE`, a comma becomes part of the name; aliases;
   `OUTBIT` argument order) except in `plumb_asm.py`.
9. `WAITEVT` mode 2 always writes `r3`, easy to misread from the field list.
10. No call/return and an 8-bit-immediate `EVTOUT` make every LCLK "subroutine" inline; with 64
    words this forced splitting logic, not only pins, over two lanes.
11. Writing a new cocotb test (registering the module, `LockstepHarness.step` semantics, building
    `plumb-golden` first or lockstep is silently skipped) is not in VERIFICATION.md.
12. No table of when an instruction's effect appears on pins (outputs after the edge, inputs read
    combinationally).

## Checker's ambiguities (CHECKER_NOTES.md, condensed)

1. **Abort threshold.** Spec: the host *can* abort after 3 consecutive clocks without valid SYNC,
   *may* abort after 8 short waits, "is allowed to" on a reserved SYNC. INTERFACE.md counts the 3rd
   undefined clock in the SYNC phase (not necessarily consecutive) and never times out waits. Both
   within the spec; the checker holds the host to INTERFACE.md.
2. **Extended START** (LFRAME# low several clocks) is legal; the model accepts it; exactly 1 clock
   is an `[iface]` check only.
3. **"Drive 1111 by the 4th clock" in an abort**: released LAD reads 1111 via pull-ups; the
   checker requires the enables on.
4. **Tval at a slow clock**: only setup before the next edge is checked, not output valid within
   11 ns of the previous edge; Plumb changes outputs several cycles after the edge.
5. **Error SYNC on a write**: whether the target keeps the data is the target's choice; this one
   discards it.
6. **Spec typos** in Table 7 (TAR/SYNC clock counts) and copy-pasted column headers; Fig. 2 is
   unambiguous.
7. **1001 (Ready More)** on a target cycle treated as undefined.
8. **Idle bus**: the spec does not say whether the host drives LAD between cycles; INTERFACE.md
   says 1111 driven.
9. **INTERFACE timing indexing** ("1 to 6 cycles after the rise"); the model uses delays 1-5.

The checker also flagged that the subset is a subset of cycle types (a full host must do DMA per
Table 3) and that the gated, slow LCLK is a real limit for hardware peripherals with internal
LCLK logic (PLL-clocked Super I/O, TPM), though legal for PCI (DC to 33 MHz, stop low).

## Judge's notes

- Files added or changed by the judge: this file, `docs/blind-trial/lpc/judge_sigrok_lpc.py`, and
  the 2-line `wait_stall` fix in the checker's test. The implementer's firmware and the checker's
  model, checks and plans are untouched.
- Criteria 1 and 2 pass only with the harness fix; without it the test fails on its own pacing of
  host bytes, not on anything the firmware does. The gate-level run was made only with the fix.
- Build products (`build/`, `test/sim_build*`) and the full logs are not committed; the commands
  above regenerate them.
