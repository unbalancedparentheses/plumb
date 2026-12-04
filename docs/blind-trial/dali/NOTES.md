# DALI blind trial: implementer notes

- Start: 2026-12-04 21:01:23 UTC. End: 2026-12-04 22:17:02 UTC. Wall time: 1 h 16 min (about 45 min of it waiting for
  the long simulations; the machine was shared with other trial runs).
- Role: DALI control device (IEC 62386-101/102), single master: sends 16-bit (and 24-bit)
  forward frames, receives 8-bit backward frames, on the logic-level bus line.
- Deliverables: [`INTERFACE.md`](./INTERFACE.md), `firmware/programs/blind_dali.pasm`
  (64 of 64 words), `test/test_blind_dali.py` (3 cocotb tests, lockstep with the Lean model).
- Sources used: this repository's README, `docs/ISA.md`, `docs/ARCHITECTURE.md`, `docs/info.md`,
  `docs/WRITEUP.md`, `docs/VERIFICATION.md`, `docs/SIGROK.md`, `firmware/plumb_asm.py`,
  `firmware/rp2350_loader.py`, `firmware/programs/{onewire_master,can_20_tx}.pasm`,
  `test/test_plumb.py`, `test/pin_capture.py`, and (to resolve two questions the docs leave open)
  `lean/Plumb/Spec/System.lean` and `src/PlumbCore.sv`, read only. DALI timing from public vendor
  pages (Microchip DALI application notes, Beckhoff EL6821 documentation, Silicon Labs AN1220)
  and general knowledge of IEC 62386; the IEC text itself was not available. The sigrok DALI
  decoder was neither read nor run.

## Outcome: full (single-master control device)

The program sends 16-bit and 24-bit forward frames at DALI timing and receives 8-bit backward
frames, reporting answer, no answer, framing error or an aborted frame to the host. My own tests
pass on Verilator in lockstep with the Lean model. Not included, and listed under Limits: the
multi-master features of IEC 62386-101 (collision detection while sending, priorities). The
outside-decoder and gate-level criteria are for the checker; I did not run them.

## What the program does

- One open-drain pad, `uio[0]`, wired-AND, idle high: the chip pulls the line low with the output
  enable, and reads the same pad back. The DALI bus is itself a wired-AND line, so the far end
  (control gear) pulls the same line low for its backward frame.
- Forward frame: start bit + 8C bits (C = 2 or 3 bytes from the host), Manchester, MSB first,
  20,833 cycles per half bit (416.66 us, 1200.02 bit/s). The start bit is sent as the last bit
  of a pseudo byte (r0 = 0xFF, its complement r3 = 0x00), and one register holds both the bit
  position (upper 3 bits, `ADDI 32` carries out after 8 bits) and the bytes left (lower bits), so
  that the whole program fits in 64 words.
- Backward frame: a 12.5 ms window for the start edge, then every mid-bit edge re-synchronises
  the decoder (wait 1.5 Te after an edge, sample, wait for the next change with a 1.6 Te
  timeout). The shared codec's NRZI decoder (`CODEC_NRZI_DEC`: carry = 1 if the sampled level is
  the same as the previous one) serves as a one-instruction edge detector, so one polling loop
  handles both edge directions.
- Status and data are two host bytes with a fetch handshake (see INTERFACE.md), then a 9.2 ms
  guard keeps the next forward frame away from the backward frame.
- The last instruction falls through to address 0 (the pc wraps modulo 64); this saved the
  64th word.

## Tests (Verilator, lockstep with `plumb-golden`)

`make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_dali`. The far end is a gear model that
decodes the forward frame from the line level alone, checks every edge is within 5 cycles of the
20,833.3-cycle half-bit grid, and answers at a chosen settling time and half-bit length.

All three pass (`TESTS=3 PASS=3 FAIL=0`, 19,615,629 cycles in lockstep, no divergence):

| Test | Scenario | Result |
| --- | --- | --- |
| `test_dali_01_query_answered` | `FF 90` answered `A5` at 8 ms, nominal timing; `0B A0` answered `00` at 10.5 ms by a gear 10 % fast | PASS |
| `test_dali_02_slow_gear_early_and_no_answer` | `FF 91` answered `FF` at 5.5 ms by a gear 10 % slow; `FF 00` and the 24-bit `C1 00 30` with no answer (status `09`, data `00`) | PASS |
| `test_dali_03_framing_error_and_abort` | corrupt backward frame (a bit with no mid-bit edge) gives `0E`; C = 2 with one byte pushed: frame cut after 8 bits, line released, status `01`; the next transaction (`01 99` answered `42`) works | PASS |

The first run failed one check of my own test: it measured the edges against the exact
20,833.33-cycle DALI half bit, and the program's 20,833-cycle half bit drifts 11 cycles over a
16-bit frame (0.0016 %, far inside DALI's +-10 %). The test now checks the edges against the
program's documented grid; the gear still samples at the exact DALI rate. A second run was
killed from outside (another job on the shared machine) after the first transaction.

## Limits (not done, by choice or because 64 words are full)

- Single master only: no collision detection while sending a forward frame and no multi-master
  arbitration or priority (IEC 62386-101 multi-master control devices need it; a single-master
  application controller does not).
- No glitch filter: any falling edge in the window starts a backward frame. A corrupted backward
  frame is reported as a framing error (0x0E) when an expected mid-bit edge is missing for 1.6 Te
  or the stop condition is low, but not every corruption is caught (DALI has no parity): a
  pattern that keeps an edge within the timeout can decode as wrong data.
- A missing frame byte aborts the frame. If the last bit sent was a 0, the line is low in its
  second half and the abort releases it 10 cycles (200 ns) after the mid-bit edge.
- The stop bit's release comes 4 cycles (80 ns) early; harmless at DALI's +-10 %.
- The host cannot poll during a transaction (see the gaps below), so it must wait a fixed worst
  case (48.2 ms for a 16-bit frame) before reading the status.
- Frames other than 8/16/24 bits (DALI-2 has 25-bit and 32-bit reserved/eDALI uses) are not
  supported; C counts whole bytes.
- Not run against `sigrok-cli` (kept blind); not run on the gate-level netlist.

## Gaps, ambiguities and errors in Plumb's documentation

1. **Assembler syntax is undocumented.** `docs/ISA.md` gives encodings, but the mnemonics the
   assembler accepts (`JC`, `JZ`, `JNZ`, `HOST_RX`, `HOST_TX`, `READ_PINS`, `WAITPIN_FALL`,
   `CODEC_NRZI_DEC`, `POLLEVT`, ...), the operand order of `OUTBIT`/`INBIT`
   (`rd, pin, dly, oeSel/peek, msb`) and `.equ NAME VALUE` (no comma: `.equ X, 1` defines the
   symbol `X,` and the later use fails with "invalid literal") are only in `firmware/plumb_asm.py`
   and the example programs.
2. **`HOST_RX` on an empty FIFO is not specified.** ISA.md says `reg[rd] <- hostRx,
   carry <- hostRxVld` but not what `hostRx` is when the FIFO is empty (the register is still
   overwritten), nor that a valid read pops the FIFO.
3. **The host cannot see `hostTxVld`.** ISA.md lists `hostTxVld` as a "strobe/flag", but the
   readback (command `0x7`) shows only the 8-bit `hostTx` on `uo_out` (checked in
   `src/PlumbCore.sv`). Nothing says how a host learns that a new byte was written, or how a
   program reports more than 8 bits. Every program has to invent a handshake; this one uses a
   busy code plus a host "fetch" byte.
4. **Reading back pauses all lanes and releases every `uio` pad.** ISA.md section 5 says lanes
   pause in configuration mode, but not that the readback itself needs configuration mode, so a
   host cannot poll a lane during a timed transaction; and that the chip drives no bidirectional
   pad in configuration mode is only in WRITEUP.md ("Reset everything") and SIGROK.md, not in the
   ISA or pinout docs. For any slow bus protocol this decides the whole host interface.
5. **Codec arbitration loser behaviour.** ISA.md says "lowest lane index wins on simultaneous
   same-cycle requests" but not what the losing lane gets. In `lean/Plumb/Spec/System.lean` all
   lanes receive the winner's response, so the loser silently gets another lane's result and its
   command is dropped.
6. **No call/return.** Not a documentation error, but ISA.md section 1's claim that common
   protocols "fit comfortably within 64 instructions" hides that every delay must be inlined
   (no subroutines, no indirect jump). DALI needed every one of the 64 words.
7. **`SHLC`/`SHRC` wording is ambiguous:** "carry <- reg[7]; reg <- {reg[6:0], carry}" does not
   say whether the old or the new carry is shifted in (not used here).
8. **`JMP` row of the opcode table** reads "`JMP cond, rd, target6` | `cond=rd`? *(Note
   below)*", a leftover editing note; the real encoding is in the semantics column.
9. **Numbers disagree between documents:** README's quick start says 87 audited theorems and 22
   cocotb tests, its documentation list says "87+ theorems, 21 cocotb tests"; docs/info.md and
   the heading of VERIFICATION.md section 1 say 50 theorems. info.md says the crossbar reaches "any of the 24
   digital pins" while ARCHITECTURE.md says 16 inputs and 16 outputs.
10. **Test entry point.** `test/Makefile` runs only `test.py` (which re-exports `test_plumb.py`);
    how to add or run a separate test module is not documented (`COCOTB_TEST_MODULES=...` on the
    make command line works).
11. **DJNZ with a zero register** loops 256 times (it decrements first); derivable from the table
    but worth a sentence, since delay loops depend on it (this program relies on it in four places).
