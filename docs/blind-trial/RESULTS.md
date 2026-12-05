# Blind protocol trial: results

Six protocols were drawn at random (`DRAW.md`, drand round 6699566) from a pool sealed before the
draw (`RULES.md`, commit `3fc703c`). For each one, an **implementer** who had not seen the protocol
in Plumb before wrote the firmware in at most 4 hours; a separate **checker**, given only the
implementer's `INTERFACE.md`, wrote an independent model of the far end from the protocol's spec;
and a **judge** ran the checker against the firmware and applied the three pass criteria of
`RULES.md`:

1. RTL simulation (Verilator) with the Lean model in lockstep on every cycle;
2. the same tests on a gate-level netlist;
3. an outside decoder (`sigrok-cli`, libsigrokdecode pinned to `71f4514`) decodes the pins to the
   expected frames, and a capture with one corrupted bit does not.

**full** means the protocol's whole role passes; **subset** means a stated part of it passes all
three; **does not fit** means it does not pass. Each judge's full report is
`docs/blind-trial/<protocol>/RESULT.md`.

## Outcomes

| # | Protocol | Implementer time (of 4 h) | Outcome | What passes / what does not |
|---|---|---|---|---|
| 1 | `lpc`: Intel Low Pin Count | 27 min | **does not fit, as RULES.md is written** | Criteria 1 and 2 pass on the implementer's subset (after one two-line harness fix in the checker's test, recorded verbatim). Criterion 3 fails because the pinned sigrok `lpc` decoder is broken: one LPC clock late on every cycle, wrong field order for writes, ignores wait states, and crashes on some cycles. A spec-built reference waveform is mis-decoded the same way, and Plumb's cycles decode byte-for-byte like the reference. With a corrected oracle the outcome would be **subset**. |
| 2 | `usb_power_delivery` | about 1 h 02 min | **subset (transmit)** | SOP messages with on-chip CRC-32, 4b5b, preamble and EOP pass all three. GoodCRC reception fails criterion 1 (one CRC violation, reproduced at gate level and by sigrok): the receive and transmit programs both used the shared codec, and the lowest lane wins it. |
| 3 | `dali`: DALI lighting | 1 h 16 min | **subset (single-master application controller)** | 16-bit forward frames, backward frames with answer / no answer / corrupted answer, send-twice, abort: all three pass. No multi-master collision detection or priorities. The pinned decoder cannot decode 24-bit frames; those were checked by the checker's model only. |
| 4 | `cec`: HDMI CEC | 1 h 03 min | **subset (initiator only)** | All three pass, with no harness fix. Not a follower: it does not acknowledge frames addressed to it; retries are left to the host. |
| 5 | `ir_irmp`: IR remotes | about 45 min | **subset** | NEC (with extended address and repeat codes) and RC-5/RC-5X pass all three. Samsung32 and SIRC frames are correct, but the held-key repeat period is missed: SIRC repeats at 63 ms (45 ms ±5 %), Samsung32 at 113.65 ms (limit 113.4 ms) when both custom bytes are `0xFF`. |
| 6 | `pjdl`: PJON PJDL | about 30 min | **subset** | Mode 1, Plumb transmitting and receiving the one-byte response: all three pass. No random back-off; the response window covers the spec timeout only for frames up to 211 bytes (212 confirmed to fail). |

**Summary: 0 full, 5 subset, 1 does not fit (because of the outside decoder, not the chip).**
Every implementer finished in 27 to 76 minutes. In all six, RTL and the Lean model agreed on every
simulated cycle, and the gate-level runs reproduced the RTL results (pin captures byte-identical
where compared). No failure was traced to the chip; the failures are firmware choices, a shared
resource conflict, and one broken decoder.

## What the trial found about Plumb

- **The 64-word program memory with no call/return was the binding constraint.** Every implementer
  hit it; CEC, DALI and PJDL use all 64 words, and several protocols were split across lanes to fit.
- **The shared codec is a hazard.** When two lanes use it, the lowest lane wins without any
  indication; this caused the USB PD GoodCRC failure.
- **Documentation gaps** reported by most implementers (each RESULT.md lists them in full): FIFO
  empty/full behaviour; readback only in configuration mode, which releases the pads; carry
  behaviour of `SHLC`/`SHRC`; assembler syntax documented only in `plumb_asm.py`; event-bus
  timing; `DJNZ` on 0 runs 256 times; test counts that disagree between documents; `make test`
  not building `plumb-golden`; and the 10 ns test clock against the 20 ns chip cycle.
- **Strict mode came later.** The on-chip load checker (PR #54) was merged after the trial.
  `blind_pjdl.pasm` and `blind_dali.pasm` fill all 64 words without ending in an unconditional
  `JMP`, so the chip now refuses them unless the debug override is set; the programs are kept as
  written and `make verify-asm` reports them as notes. The other nine blind-trial programs pass
  the checker.

## Procedure notes

- Checkers received only the implementer's `INTERFACE.md`, never the firmware or notes (`DRAW.md`).
- Judges could make only minimal harness or integration fixes and had to record each one and say
  whether it could hide a failure. Fixes made: LPC, two lines in the checker's test (`wait_stall`);
  IR, 5 ms of extra trailing idle in the sigrok capture (the decoder reports a frame only after
  15.5 ms of silence); PJDL, reading sigrok's per-byte output instead of its frame summary; CEC,
  criterion 3 decoded on the whole-line view because the status read ends each run segment before
  the final ACK (both views are in the report). None changed the firmware or a checker's model.
- Gate level used the Yosys netlist synthesized from the then-current `src/`. The only routed
  netlist (release `layout-cb02e83`) predates later `src/` changes, so it is not the criterion;
  a partial PJDL run on it passed its first two frames.
- The protocol census (PR #29, merged after the trial) added NEC, RC-5 and SIRC programs. They were
  written on a separate branch the IR implementer never saw, after the IR implementer had finished.
- All runs were on 2026-12-04, with the machine heavily loaded; wall times of judge runs are not
  comparable to each other.
