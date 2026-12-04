# PJDL blind trial: implementer's notes

- Start: 2026-12-04 21:01:45 UTC. End: 2026-12-04 21:31:36 UTC. Wall time: about 30 minutes.
- Protocol: PJDL v5.0 (PJON), mode 1, Plumb as transmitter, receiving the synchronous response.
- Sources used: this repository (README, `docs/ISA.md`, `docs/ARCHITECTURE.md`, the assembler,
  `firmware/programs/*.pasm`, `test/test_plumb.py`, `firmware/rp2350_loader.py`, and the Lean
  spec `lean/Plumb/Spec/Fifo.lean` / `System.lean` to settle FIFO behaviour the docs do not
  state); the public PJDL v5.0 specification
  (`PJON/src/strategies/SoftwareBitBang/specification/PJDL-specification-v5.0.md`) and, for the
  points the spec leaves open, PJON's reference implementation of it
  (`SoftwareBitBang.h`, `Timing.h`). No sigrok decoder source was read; nothing under
  `docs/blind-trial/checkers/` was read. `src/` and `lean/Plumb/RTL/` are unchanged.

## Outcome

**Full**, for mode 1, with the caveats under Limitations. Plumb sends PJDL frames with
carrier sense, the 3-pad frame initializer and padded bytes, keeps the bus busy after the frame,
and receives and reports the synchronous response (PJON ACK). My own tests pass on Verilator
in lockstep with the Lean model (24/24 in `make test`, including the 2 new ones);
`make verify-asm` passes (the program fits in 64 words). Not run by me: gate level, routed
netlist, and the sigrok decoder (I was not allowed to read the decoder; I did not run it either).

If the checker counts only modes, it is a subset: **mode 1 only**. Modes 2..4 need only other
delay constants (new NOP/LDI immediates), not a different program.

## What was built

- `firmware/programs/blind_pjdl.pasm`: exactly 64 words (the whole lane memory; the last word
  relies on the PC wrapping from 63 to 0).
- `docs/blind-trial/pjdl/INTERFACE.md`: pins, host protocol, cycle timing, report.
- `test/test_blind_pjdl.py` (imported by `test/test.py`), two cocotb tests in lockstep with the
  Lean model, against an independent far-end model (live PJDL receiver + responder) and an
  offline decoder written from the spec:
  - `test_pjdl_frame_with_ack`: a 5-byte frame streamed through the 4-deep FIFO, ACK `0x06`
    after a short latency; then a 1-byte frame answered `0x15` with a 13 µs latency, so the
    response starts under the next keep-busy pulse. Checks the wire cycle-exact against
    INTERFACE.md, the spec tolerances, the keep-busy pulse positions and lengths, no bus
    contention, and the HOST_TX readback.
  - `test_pjdl_no_response_and_no_ack_requested`: silent far end, exactly `T-1` keep-busy
    pulses then `0x00`, and listening at least the PJDL response timeout; then `T = 0`: the
    bus is released after the frame and nothing else is driven.

## Choices where the PJDL spec is open

- Preamble: none beyond the first pad (the spec allows 0..11000 µs; PJON's default
  `SWBB_PREAMBLE = 1` is the same).
- Keep-busy: 11 µs high pulses with ~5.7 µs released between them (the spec's figure shows
  pulses with gaps; it does not give the gap).
- Response: sync pad, then the byte with its own sync pad, as the spec says ("prepended with an
  additional synchronization pad").
- Carrier sense: 545.7 µs of low bus (spec: one byte plus latency plus a small random time); no
  random part, since the chip has no free-running random source that a lane can read cheaply
  and there is no room left in the 64 words.
- Response timeout: the host passes it (`T`), since the program cannot hold N through the frame
  (all four registers are in use) and some frames do not request a response.

## Limitations (honest list)

- 64 words is the binding constraint: the program uses all of them. Because of it:
  - after a response pad is accepted, the three edge waits have no time-out (a far end that
    stops mid-response hangs the lane until a soft reset);
  - the low bit after each response pad is not checked, and the response pad's maximum length
    is not checked (only a minimum of ~55.5 µs);
  - `T` is popped without a validity check;
  - a response byte `0x00` reads the same as "no response";
  - no random back-off and no collision detection while transmitting (PJDL makes active
    collision avoidance optional).
- Last data bit of each byte is 4 cycles (80 ns) long, of the frame 2 cycles: well inside the
  +17 µs tolerance.
- The host must stream bytes in time; a late byte stretches a bit on the wire.
- Only mode 1 (constants in the program; modes 2..4 need different NOP/LDI values).

## Gaps, ambiguities and errors in Plumb's documentation

1. **HOST_RX and the FIFO** (`docs/ISA.md` §3, §5): the docs do not say that `HOST_RX` pops
   the FIFO, what the register gets when the FIFO is empty (the stale head entry, from
   `Spec/Fifo.lean`; only `carry = 0` tells you), or that a push into a full FIFO is
   **dropped** (not overwritten). I had to read the Lean spec to know how fast a host may stream.
2. **No status for the host while lanes run.** `hostTxVld` is in the lane state but the host
   cannot see it; readback (`0x7`) exposes only `hostTx`, and only in `cfg_mode`, which pauses
   every lane. A host cannot poll "frame done" without stretching whatever is on the wire. The
   docs do not mention this trade-off; I had to make the host wait out the computed timing.
3. **`JMP` row of the opcode table** says "`cond=rd`? *(Note below)*" and there is no note below.
   The mnemonics `JC`, `JZ`, `JNZ` and the `WAITPIN_*`, `HOST_RX/TX`, `READ_PINS`, `WRITE_PINS`,
   `POLLEVT` aliases exist only in `firmware/plumb_asm.py`; ISA.md has no assembler syntax
   section (operand order of `OUTBIT/INBIT rd, pin, dly, peek/oeSel, msb` had to be read from
   the assembler source).
4. **No "jump if carry clear"** and no call/return; worth stating in ISA.md as design limits,
   because they decide program layout (I used fall-through tricks to save words).
5. `OUTBIT` shift fill bit is not stated (it is 0); `SHLC/SHRC` say "carry" without saying it
   is the old carry (it is, per `Spec/ISA.lean`).
6. **WAITPIN timing**: the docs say what the condition is but not on which cycle relative to the
   pin change it fires (it fires on the cycle `uio_in` shows the new level), and that it has no
   time-out: worth a sentence, since every receive path depends on it.
7. **PC wrap**: ISA.md says the PC wraps modulo 64, good; but it does not say what unloaded IMEM
   words contain after a previous, longer program was loaded (presumably the old words), so a
   program shorter than 64 words that relies on wrap is unsafe.
8. **Electrical model for bidirectional lanes** (`docs/ARCHITECTURE.md`): it says lane 2 is
   "ideal for open-drain", but not that `uio_in` reads the pad (so the chip sees its own drive),
   nor how a test should model a pull-down/pull-up bus. I copied the CAN/1-Wire test pattern.
9. **Test plumbing**: adding a test means importing it in `test/test.py`; `test/Makefile.gate`
   runs only `test_plumb`, so new test files are not run at gate level unless added there. The
   tests clock at 10 ns while the docs time everything at 50 MHz (harmless, but confusing when
   reading `ns` in the logs).
10. README says "22 cocotb tests", `docs/VERIFICATION.md` says 21; `make test` ran 22 before my
    2 were added. Minor, but the counts disagree.

## Time

About 30 minutes of wall time (21:01:45 to 21:31:36 UTC), of which roughly 10 were simulator
builds and runs. The 64-word limit took most of the thinking: the first full design was 77 words
and had to be cut to 64.
