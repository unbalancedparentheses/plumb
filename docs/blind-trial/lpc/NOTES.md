# LPC host, blind trial: implementer's notes

- Protocol: Intel Low Pin Count bus; Plumb plays the host.
- Start: 2026-12-04 21:01:09 UTC (`date -u`). End: 2026-12-04 21:28:34 UTC. Wall time: 27 min 25 s (of the 4 h limit).
- Sources: this repository (README, `docs/ISA.md`, `docs/ARCHITECTURE.md`, `docs/info.md`,
  `firmware/plumb_asm.py`, `firmware/rp2350_loader.py`, `firmware/programs/swd_host.pasm`,
  `test/test_plumb.py`, and the Lean specs `lean/Plumb/Spec/{ISA,System,Crossbar,Fifo}.lean`),
  and the Intel *Low Pin Count Interface Specification* rev 1.1 (251289-001, Aug 2002), from
  the archive.org mirror of Intel's download center. I did not read any sigrok decoder or
  anything under `docs/blind-trial/checkers/`, and did not run sigrok.

## Outcome: subset

What works (tested on Verilator, every cycle in lockstep with the Lean golden model):
target I/O read, I/O write, memory read and memory write cycles with START, CYCTYPE+DIR,
16- and 32-bit ADDR (MSN first), DATA (LSN first), host and target TAR, any number of short
or long wait SYNCs, ready and error SYNC (error read still transfers data), and an abort
(LFRAME# low 4 clocks, LAD 1111 driven on the 4th, then LFRAME# high) when no target answers.

The subset, precisely:

1. **LCLK is far slower than 33 MHz and not free-running.** Each LPC clock is one 20 ns
   high pulse made on demand; rise to rise is 6 cycles at best (8.3 MHz), 15 cycles
   (3.3 MHz) while the host drives nibbles, and LCLK stops low between cycles and while the
   host is late with bytes. PCI (LCLK is the PCI clock) allows DC to 33 MHz and a clock
   stopped low, and 20 ns high is above PCI's 11 ns minimum, so this is a legal PCI clock,
   but it is not the 33 MHz continuous clock a real LPC system has; LPC parts that time
   things off LCLK, or that need it running, would not work.
2. **Two lanes**, not one: 6 signals do not fit in a lane's 4 outputs. Lane 2
   (`blind_lpc.pasm`) drives LAD; lane 3 (`blind_lpc_clk.pasm`) drives LCLK and LFRAME# and
   reads LAD through the input crossbar. The trial asked for one `blind_lpc.pasm`; there are
   two files.
3. **External pulls needed, and a host rule.** Reading results needs cfg mode, which floats
   every `uio` pad; so LCLK needs a pull-down (LFRAME#/LRESET# pull-ups, LAD pull-ups are in
   the LPC spec anyway), and the host must enter cfg mode only while LCLK is low.
4. LRESET# is held high, never asserted. No DMA, bus master, firmware memory cycles, LDRQ#,
   SERIRQ, CLKRUN#, LPCPD#. Short-wait SYNC has no 8-clock time-out (the spec says the host
   *may* abort); the "3 clocks without SYNC" count is over the whole SYNC phase, not only
   consecutive clocks.

Program sizes: lane 2 60/64 words, lane 3 63/64. The 64-word memory, not speed, decided most
of the design.

## Design in one paragraph

Lane 2 sets LAD while LCLK is low, then asks lane 3 for a clock with `EVTOUT 1` (plain) or
`EVTOUT 3, EVTOUT 2` (START, LFRAME# low), and waits a fixed `DELAY 8` that covers lane 3's
pulse. Lane 3 sits in `WAITEVT 0, 1`, reads the event bus one cycle later with `READEVT`
(so 2-cycle events carry a code), and makes the pulse. After the host TAR, lane 2 hands the
bus over with a 2-cycle code (read or write); lane 3 then makes its own clocks for SYNC,
read DATA and the target TAR (or the abort), publishes the read data, and answers lane 2 with
a 2-cycle code (ready, error, abort) that lane 2 publishes as the status.

## Gaps, ambiguities and errors in Plumb's documentation

1. **cfg mode floats every `uio` pad and replaces `uo_out` with the readback byte.**
   `docs/ISA.md` section 5 says the readback lane is "exposed on `uo_out[7:0]` while
   `cfg_mode == 1`" but not that `uio_oe` is forced to 0 at the same time; that is only in
   `chipOutputs` (`lean/Plumb/Spec/System.lean`). Every protocol that reads results while
   running is affected: any output, including a clock, glitches when the host reads. This
   cost the most design thought (pull-down on LCLK, the "only while LCLK is low" rule).
2. **The host can read results only in cfg mode**, which pauses all lanes, and each lane has
   a single 8-bit `hostTx` with no queue. `hostTxVld` is in the lane state but the host cannot
   see it in the readback, so a host cannot tell a fresh value from a stale one; I had to add
   a "busy" value (0x00) convention.
3. **The host RX FIFO drops a push when full** (`stepRxFifo`, `canPush`), and the host cannot
   see the fill level. `docs/ISA.md` says "4-deep circular FIFO" but not what happens on
   overflow. A memory write is 6 bytes, so the host must pace its pushes.
4. **Inter-lane event timing is not written down.** `docs/ISA.md` says `evtOut` is a 1-cycle
   pulse; that it is visible to other lanes on the *next* cycle (the bus is the OR of the
   registered `evtOut`s) and is also seen by the emitting lane only follows from
   `stepChip`. `WAITEVT` mode 0 does not record which bit woke it, and `EVTOUT` takes only an
   immediate, so passing a code needs a 2-cycle event plus `READEVT` one cycle later.
5. **Pin crossbar details are only in Lean.** The physical numbering for command `0x4`
   (`ui_in[k]` = k, `uio_in[k]` = 8+k), and that command `0x3` routes a logical pin's value
   *and* its output enable together, come from `System.lean`/`Crossbar.lean`. `docs/info.md`
   says the crossbar reaches "any of the 24 digital pins"; it is 16 in and 16 out.
6. **One lane = 4 outputs is the real limit for parallel buses**, and nothing in the docs
   shows a protocol split over two lanes (programs, loading, synchronisation). The assembler
   and `verify_asm_match.py` assume one file per lane.
7. **`SHLC`/`SHRC` wording.** `carry ← reg[rd][7]; reg[rd] ← {reg[rd][6:0], carry}` reads
   like an 8-bit rotate; the Lean model uses the *old* carry (9-bit rotate through carry).
   I wanted a nibble swap and had to check the Lean source.
8. **Assembler syntax is undocumented**: `.equ NAME VALUE` (a comma, `.equ D, 8`, makes the
   name `D,`), the aliases `JC`, `JZ`, `JNZ`, `HOST_RX`, `HOST_TX`, `READ_PINS`,
   `WRITE_PINS`, `READEVT`, `POLLEVT`, `WAITPIN_*`, and the argument order of
   `OUTBIT rd, pin, dly, oeSel, msb` are only in `plumb_asm.py`. `docs/ISA.md` gives encodings
   and field names but no assembly syntax.
9. **`WAITEVT` mode 2 always writes `r3`**, whatever `rd` is; the table says
   `r3 ← {4'b0, evtIn}` but the field list above it says `mode=rd`, which is easy to misread.
10. **No call/return and an 8-bit immediate `EVTOUT`** make every LCLK "subroutine" inline;
    with 64 words this is what forced the two-lane split of *logic* (not only of pins): lane 3
    runs the SYNC/DATA/TAR phases because lane 2 had no room.
11. **Writing a new cocotb test**: how to add a test module (import it from `test/test.py`,
    or `COCOTB_TEST_MODULES=...`), that `LockstepHarness.step` takes the `uio_in` the chip
    sees in that cycle and returns the outputs after the edge, and that `plumb-golden` must be
    built first (`lake build plumb-golden`, otherwise lockstep is silently skipped) are not
    in `docs/VERIFICATION.md`; I learned them from `test/test_plumb.py`.
12. `docs/ISA.md` section 2 lists timings in cycles for shipped programs; there is no table of
    what each instruction does to output pins in the same cycle (outputs change after the
    edge in which the instruction executes, inputs are read combinationally in the cycle).
    The test-harness convention made this clear, the docs did not.

## Tests

`test/test_blind_lpc.py` (also imported from `test/test.py`, so `make test` runs it):

- `test_blind_lpc_io_and_memory_cycles`: I/O write (POST code 0x5A to 0x80), I/O read with two
  short waits, memory write and read back at 0xFFFFFFF0 with 12 long waits, memory read with
  an error SYNC. Checks the nibble and LFRAME# on every LCLK rising edge against the spec's
  field order, the target's decoded cycles, the statuses and read data, no LAD contention in
  any cycle, LCLK high for exactly 1 cycle, and that host outputs never change with LCLK high
  and are stable at least 2 cycles before each rise.
- `test_blind_lpc_no_response_abort`: no target answers an I/O read; checks 3 SYNC clocks,
  4 abort clocks with LFRAME# low and LAD 1111 on the 4th, one LFRAME#-high clock, status
  0x0C, and that the next cycle works.
- `test_blind_lpc_slow_target`: the target's LAD changes arrive 3 cycles late
  (`LPC_LAG`); passes for 0 to 5, fails at 6, which is the margin stated in INTERFACE.md.

Run: `nix develop -c make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_lpc`
(build `plumb-golden` first). Full `make test`: 25/25 pass. `make verify-asm`: both programs
assemble and fit.

The target model in the test is mine, written from the spec, so it shares my reading of the
spec; the independent checker's model is the real test.
