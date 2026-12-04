# ir_irmp: implementer's notes

## Time

- Start: 2026-12-04 21:01:38 UTC (`date -u` before the first command).
- End: Fri Dec  4 09:44:57 PM UTC 2026 (before the final commit and the PR)
- Wall time used: about 45 minutes (limit 4 h). Roughly: 15 min reading docs and the Lean spec, 10 min design, 5 min firmware (it worked on the first golden-model run), 15 min tests and notes; the four Verilator runs take about 9 minutes each (run in parallel).

## Outcome

**Subset**, on my side of the trial: NEC (incl. extended address), the NEC repeat frame,
Samsung32, Sony SIRC 12/15/20 and Philips RC-5, out of the ~50 protocols IRMP decodes. For these
the full transmitter role is done: the demodulated receiver-style output (active low) and the
modulated carrier. Other IRMP protocols (RC-6, JVC, Kaseikyo, Denon, ...) are not implemented;
lane 0 has 2 of 64 words left, so adding them would need another design (e.g. moving more of the
encoding to the host).

My own tests pass (below). The trial's pass criteria (the independent checker's test, the
gate-level run and the sigrok `ir_irmp` decode) are not mine to run; I could not run sigrok at all
(no `sigrok-cli` in the shell). Unit lengths are within 0.05 % of the specified values, so they
should be well inside any IR decoder's tolerance, but that is a prediction, not a result.

## What was built

- `firmware/programs/blind_ir_irmp.pasm` (lane 0, 62 of 64 words): frame encoder.
- `firmware/programs/blind_ir_irmp_mod.pasm` (lane 1, 44 words): unit timing, demodulated
  output and carrier.
- `test/test_blind_ir_irmp.py`: four cocotb tests on Verilator, every cycle compared with the
  Lean golden model (`plumb-golden`), decoded by an independent decoder written from the public
  protocol timings (not from the firmware's numbers).
- `docs/blind-trial/ir_irmp/INTERFACE.md`: pins, host format, timing.

Protocols: NEC (and NEC extended: the host gives all 32 bits), NEC repeat frame, Samsung32,
Sony SIRC 12/15/20, Philips RC-5 (and RC-5X framing, since the host gives all 14 bits).
Outputs: `uo_out[4]` demodulated, active low (TSOP-style); `uo_out[5]` carrier for an LED.

### Why two lanes

One lane cannot do it with carrier output. Generating a carrier needs a period loop (one counter),
a unit or mark length needs a second counter, and the encoder needs the data byte, a bit count
and the protocol's symbol table. A lane has four 8-bit registers, no stack and no `CALL`/`RET`, so
a shared "send one mark of N units" routine cannot return to its caller without a register to
dispatch on. Duplicating the mark loop inline per protocol does not fit 64 words.

So the work is split. Lane 1 owns time: it plays one *unit* (a protocol's time quantum, K carrier
periods) at a time and asks lane 0 for the next unit with an event pulse; lane 0 answers within a
fixed 3 cycles with "mark", nothing ("space") or a mode code (unit length and carrier frequency).
Lane 0 owns the protocol: it turns each payload bit into a short unit pattern (a byte with a
sentinel bit, shifted out MSB first), which makes the encoder table-driven: every protocol's 0 bit
is "space, mark" and only the 1-bit pattern (one register) differs. Pulse-distance and
pulse-width bits are written space-first so that this holds (the mark that opens each NEC bit
closes the leader; the last mark is the stop bit). RC-5 bits are inverted on load so the same
rule gives Manchester.

Every unit has an identical 11-cycle handshake, so all edges fall exactly on unit boundaries.

### Simplifications (stated in INTERFACE.md)

- The host packs the frame bits in wire order (LSB of the first payload byte first). For NEC,
  Samsung32 and SIRC this is the natural LSB-first value; for RC-5 (MSB first on the wire) the
  host reverses the 14 bits. The chip does not build RC-5's start/toggle bits or NEC's inverted
  bytes itself; the host supplies them (which also allows NEC extended and RC-5X).
- Unit lengths are quantised to whole carrier periods: NEC 562.6 µs (spec 562.5), SIRC 600.2 µs
  (600), RC-5 889.2 µs (888.9). NEC's carrier is 37.34 kHz instead of 38 kHz (21 periods per
  unit); SIRC 40.0 kHz and RC-5 36.0 kHz are exact.
- The gap after a frame is a fixed 72 units. Frame repetition timing beyond that minimum is the
  host's job (it decides when to push the next frame or NEC repeat).
- No status is reported back to the host (no `HOST_TX`).

## Gaps, ambiguities and errors in Plumb's documentation

Each found while building this, with where I had to go for the answer.

1. **Event-bus timing is not stated cycle by cycle.** ISA.md says `evtOut` is a 1-cycle pulse and
   the README says lanes "signal each other on the next cycle", but not exactly when a `WAITEVT`
   or `READEVT` in another lane sees an `EVTOUT`, nor that a lane sees its own events on the bus.
   I read `lean/Plumb/Spec/System.lean` (the bus is the OR of the registered `evtOut` of all four
   lanes: an `EVTOUT` executed on cycle c is visible to every lane, itself included, on cycle
   c+1 only). The request/answer handshake depends on this; it should be in ISA.md §2 with an
   example latency (EVTOUT at c, WAITEVT completes at c+1, answer EVTOUT at c+2 or later,
   READEVT sees it one cycle after that).
2. **Which instructions leave `carry` unchanged is not stated.** The opcode table lists what each
   instruction sets but never says "all other instructions leave carry unchanged". My encoder
   carries a bit in `carry` across `MOV`, `LDI`, `JNZ`/`JZ`, `WAITEVT`, `EVTOUT` and `NOP`; I
   confirmed in `lean/Plumb/Spec/ISA.lean` that ALU `MOV`/`AND`/`OR`/`XOR`/`NOT` keep it.
3. **Host FIFO overflow and empty reads are undocumented.** ISA.md says the FIFO is 4 deep but not
   that a push into a full FIFO is silently dropped (`lean/Plumb/Spec/Fifo.lean`), nor what
   `HOST_RX` loads into `rd` when the FIFO is empty (the stale head). Anyone streaming more than 4
   bytes needs the first; the second matters for a program that does not branch on carry.
4. **Assembler mnemonics are only in `firmware/plumb_asm.py`.** `JZ`/`JNZ`/`JC`, `HOST_RX`/
   `HOST_TX`, `READ_PINS`/`WRITE_PINS`, `READEVT`/`POLLEVT`, `WAITPIN_FALL` etc., `SETC 1`, the
   optional `OUTBIT`/`INBIT` operands and `.equ` are not in ISA.md; you have to read the
   assembler. The JMP row of the opcode table says "*(Note below)*" and there is no note.
5. **No subroutine idiom.** There is no `CALL`/`RET` and `JMP` targets are immediate, so shared
   code needs a dispatch register. With four 8-bit registers this is the main limit on what fits
   one lane; the docs do not discuss it or show a pattern (e.g. splitting work across lanes with
   events, as done here).
6. **Outputs during configuration.** ISA.md §5 says the readback lane is "exposed on
   `uo_out[7:0]` while `cfg_mode == 1`", but not plainly that this *replaces every lane's output
   pin* on `uo_out` for the duration of every non-streamed host command. For an idle-high output
   (an IR receiver line, UART) each host push makes the line show the readback byte for 64 cycles.
   `scripts/sigrok_check.py` explains it in a comment; it belongs in ISA.md/info.md. Related: after
   reset all outputs are 0 until a program sets them, so an active-low output starts "active".
7. **Long protocols vs. the lockstep harness.** `LockstepHarness.step` makes one blocking
   round trip to `plumb-golden` per cycle. IR frames are tens of milliseconds (millions of cycles);
   I added a batched variant (`BatchedLockstep` in my test: same per-cycle comparison, pipe flushed
   every 4,096 cycles). Even so Verilator + cocotb runs at about 10,000 cycles/s here, so one test
   takes about 9 minutes (about 11,500 cycles/s). The docs give no guidance on simulating millisecond-scale protocols.
8. **Deliverable vs. lanes.** The trial expects one `blind_<name>.pasm`; this design needs two
   programs (lane 0 and lane 1). `make verify-asm` handles that fine (every `.pasm` must fit), but
   nothing in the docs or the loader describes a multi-lane program as one unit.
9. **`docs/info.md`/`ARCHITECTURE.md` theorem and test counts disagree with README** (50 vs 87
   theorems, 18/21/22 tests). Not a blocker, but it makes it hard to know which document is current.
10. **No `sigrok-cli` in the nix shell.** `make sigrok-check` (part of the pass criteria) needs
    it, but `nix develop` does not provide it, so I could not run the outside-decoder check locally
    (I would not have used the ir_irmp decoder source in any case).

## Verification run

- `make verify-asm`: both programs assemble and fit (62 and 44 words).
- `make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_ir_irmp` (one process per test
  with `COCOTB_TEST_FILTER=<test> SIM_BUILD=sim_build/ir_<test>` to run them in parallel); every
  cycle compared with `plumb-golden`:

| Test | Cycles in lockstep | Decoded |
| --- | --: | --- |
| `test_ir_nec_frame_and_repeat` | 6,256,915 | NEC 0xE916FB04 (addr 0x04, cmd 0x16), then a repeat frame; carrier 37.34 kHz, duty 0.33 |
| `test_ir_samsung32` | 3,306,915 | Samsung32 0xFD020707 |
| `test_ir_sirc_12_and_20` | 5,006,915 | SIRC-12 (cmd 0x15, addr 1) and SIRC-20 (cmd 0x33, addr 0x1A, ext 0xC5); 40.00 kHz, duty 0.35 |
| `test_ir_rc5` | 6,256,915 | RC-5 0x3175 and 0x380C (toggle bit flips); 36.00 kHz, duty 0.32 |

The tests are not added to `test/test.py` (so `make test` is unchanged): together they take about
35 CPU-minutes on Verilator.
