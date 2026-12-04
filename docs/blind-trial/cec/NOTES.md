# HDMI CEC initiator: implementer's notes

- Protocol: HDMI CEC (HDMI 1.4b, Supplement 1), Plumb as **initiator**.
- Start: 2026-12-04 21:01:30 UTC. End: 2026-12-04 22:04:55 UTC. Wall time: about 1 h 05 min (of the 4 h limit), most of it waiting on the 33-minute lockstep simulation.
- Sources used: this repository's README, `docs/ISA.md`, `docs/ARCHITECTURE.md`,
  `firmware/plumb_asm.py`, `firmware/rp2350_loader.py`, the programs `can_20_tx.pasm` and
  `onewire_master.pasm` (closest open-drain examples), `test/test_plumb.py` (harness, CAN and 1-Wire
  tests), and `lean/Plumb/Spec/ISA.lean` to settle two semantic questions (below). CEC timing from
  the public CEC specification (HDMI 1.3a/1.4b Supplement 1, "Consumer Electronics Control", the
  bit timing and frame description) from memory and public summaries. I did not read any sigrok
  decoder or anything under `docs/blind-trial/checkers/`. I did not change `src/` or `lean/Plumb/RTL/`.

## Outcome: full (initiator role)

The initiator role as specified: messages with standard bit timing, ACK read back, plus
arbitration read-back, the broadcast ACK inversion, signal free time and status. Both of my tests
pass on Verilator in lockstep with the Lean model (gate level and sigrok are for the checker
stage). The optional "plus", receiving messages, is **not** done (reason below). Whether the
checker agrees is decided by its independent test, not by this note.

## What was delivered

- `firmware/programs/blind_cec.pasm`: 64 of 64 words. Lane 2, open drain on `uio[0]`.
- `docs/blind-trial/cec/INTERFACE.md`: pins, host protocol, timing in cycles, status codes.
- `test/test_blind_cec.py`: two cocotb tests, every cycle checked against the Lean golden model.
  Run with `make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_cec` (about 33 minutes on Verilator, 17.2 million cycles;
  not added to `make test` because of that).
  - `test_20`: `<Image View On>` 0x40 0x04 to the TV, ACKed by an independent follower model
    (status 0x04); a 5-block broadcast `<Report Physical Address>` 0x4F 0x84 0x10 0x00 0x04 with
    the 5th byte streamed while the frame runs, not rejected (status 0x04). Every bit checked
    against the spec windows and the exact cycle counts of INTERFACE.md; EOM only on the last
    block; >= 7 bit periods of free line between the frames; the pad never drives high.
  - `test_21`: a NACKed header to an absent device (status 0x03, header only with EOM 0, the
    queued byte dropped); the start bit waits >= 7 bit periods after another device's 1 ms low;
    arbitration against a second initiator (0x30 vs 0x40, Plumb loses on header bit 1): status
    0x01, Plumb stops driving, the winner's frame reaches the TV intact and is ACKed.

## What the program does (and does not)

Does: signal free time (line high >= 16.9 ms, restarted when the line goes low), start bit,
header and data blocks MSB first, EOM from the host FIFO, ACK read at 1.05 ms with the broadcast
inversion (destination 15), read-back of every bit sent as 1 (arbitration loss in the header,
bus error elsewhere), stop on the first failure, status to the host, discard the rest of a
failed message.

Does not:
- **Receive** (the "plus"): not done. The initiator takes all 64 words, so a receiver would have to
  be a separate program; and HOST_TX is a single byte register, so a receiver could only hand
  bytes to the host if the host polls once per block (24 ms).
- **Resynchronise to another initiator's falling edges.** Each bit cell is timed from Plumb's own
  falling edge. During arbitration a competitor whose edges lead Plumb's (the test's case) is
  fine; if Plumb's edges lead a slower competitor's by more than ~0.45 ms (both within spec
  tolerances), the read-back could misjudge. Arbitration is decided within the first 4 bits, so
  the drift is small in practice.
- Retry on NACK / lost arbitration: left to the host (resubmit; the program waits >= 7 bit
  periods, which covers the 3- and 5-period minimums).
- Detect a follower's error notification (low for ~3.6 ms): a long low during one of Plumb's own
  0 bits is not distinguished; during a 1 bit it shows as a read-back failure (status 0x01).
- Signal free time is always 7 bit periods (the spec's minimum is 3 for a retry, 5 for a new
  initiator): compliant, a little slower.

Fitting it in 64 words took these tricks, worth knowing for the next person:
every wait loop runs **256 times** (`DJNZ` from 0 wraps) so loops need no `LDI`; one bit-cell
routine serves start, data, EOM and ACK bits, driven by a code in r3 whose bit 0 is shifted into
`outOe` by `OUTBIT` (release-if-1 in one instruction) and whose bit 1 is the expected level,
XORed with the sampled level; the remaining bits of the code say what follows the bit; the start
bit is a "0" cell preceded by 2.15 ms of extra low; no length byte (FIFO empty = last block).

## Gaps, ambiguities and errors in Plumb's documentation

1. **HOST_RX on an empty FIFO** (ISA.md §3, `HOST_IO` sub 1): says `reg[rd] ← hostRx`,
   `carry ← hostRxVld` but not what `hostRx` is when the FIFO is empty. From
   `lean/Plumb/Spec/Fifo.lean` it is the stale byte at the read pointer, so the register is
   overwritten with old data. A program must branch on carry before trusting the register (I use
   the FIFO being empty as "last block", so this mattered).
2. **FIFO overflow and flushing** are not documented: a push into a full FIFO is silently dropped
   (`canPush` in Fifo.lean); the host cannot read the FIFO's fill level; soft reset (`0x6`)
   preserves the FIFOs, so nothing but a full reset empties one. A protocol that aborts mid-message
   (NACK, lost arbitration) has to drain the rest of the message in firmware, and the host has to
   be told not to push more.
3. **SHLC / SHRC** (ISA.md §3.1): "`carry ← reg[7]`; `reg ← {reg[6:0], carry}`" reads, in order, as
   if the *new* carry is shifted in. The Lean model shifts in the *old* carry (rotate through
   carry). I settled it from `ISA.lean` and the comment in `can_20_tx.pasm`.
4. **Assembler syntax is not documented outside `plumb_asm.py`**: the pseudo-mnemonics `JC`, `JZ`,
   `JNZ`, `HOST_RX`, `HOST_TX`, `SETC n`, `WAITPIN_*`, and the operand order
   `OUTBIT rd, pin, dly, oeSel, msb` / `INBIT rd, pin, dly, peek, msb`. ISA.md gives only the
   bit fields. The assembler silently masks the OUTBIT/INBIT delay to 6 bits and jump targets to 6
   bits, so an out-of-range value assembles to a different instruction without an error.
5. **Millisecond timing idioms**: `NOP` covers at most 256 cycles (5.12 µs), so every CEC phase
   (0.45 to 2.2 ms) is a loop. Not stated anywhere: `DJNZ` on a register that is 0 runs **256**
   times (0 - 1 = 255 ≠ 0), so a loop needs no `LDI` when its counter is already 0. That idiom is
   what made the program fit; it deserves a line in ISA.md §2 next to "`NOP`/`DJNZ` loops cover
   longer times".
6. **Status readback** (ISA.md §5, command `0x7`): the host can read `hostTx` only in config mode,
   which pauses every lane, and `hostTxVld` is not visible to the host, so it cannot tell a fresh
   value from a stale one. Programs have to invent their own "busy" value (this one writes 0x00
   when it takes a message). Worth saying explicitly.
7. **No subroutine call or indirect jump** is a fact of the ISA, but README/ISA.md say "common and
   stretch protocols fit comfortably within 64 instructions". A CEC initiator (one bit-cell routine
   with four timed phases, signal free time, start bit, arbitration and ACK handling, status)
   needs exactly 64 words after aggressive sharing; there is no room for the receive side in the
   same lane.
8. **Testing ms-scale protocols**: the lockstep harness in `test_plumb.py` does one pipe round
   trip to `plumb-golden` per cycle, about 8,000 cycles/s here (`test_11` takes 14 s for 108k
   cycles). One CEC frame is 1.5 to 7 million cycles. Nothing documents how to run a single test or
   module (`COCOTB_TEST_FILTER=...`, `COCOTB_TEST_MODULES=...`) or how to add one. I subclassed the
   harness to read the golden model's answers in batches of 1,024 cycles (same per-cycle check).
9. **Test clock**: tests run `Clock(dut.clk, 10, unit="ns")` (100 MHz in simulation) while all
   documentation and `pin_capture.py` count 20 ns cycles. Harmless, since everything is in cycles,
   but confusing on first read.
10. ISA.md's `JMP` row ("`cond=rd`? *(Note below)*") refers to a note that is actually inline in the
    same cell; small, but it made me double-check the encoding in the assembler.
11. Not a gap I hit, but noticed: the event bus semantics (`evtIn` = OR of all four lanes'
    `evtOut`, including the lane's own) are only in `lean/Plumb/Spec/Crossbar.lean`, not in ISA.md.
