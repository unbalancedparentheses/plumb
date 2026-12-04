# PJDL checker notes

## Sources

- PJDL specification v5.0 (PJON project, `src/strategies/SoftwareBitBang/specification/PJDL-specification-v5.0.md`,
  revision 24/07/2020): the mode table, the tolerances, the frame and byte format, medium access,
  the synchronous response.
- PJON's reference implementation (`SoftwareBitBang.h`, `Timing.h`), read only to settle what the
  spec leaves open: how a receiver samples, how the sender keeps the line busy. Where its numbers
  differ from the spec (Timing.h uses 40/112 us on AVR), the checker uses the spec's.
- The implementer's `INTERFACE.md`: lane, pin, host FIFO order, the T formula, pop times.
- Not read: the `blind_*` firmware, the implementer's notes and tests, the `blind/pjdl` branch,
  PR #33, any sigrok decoder.

## Rules checked

Mode 1 at 50 MHz (50 cycles per us). The spec's tolerances are "-x/+y us" per bit; the checker
takes them as inclusive bounds at cycle resolution.

| Rule | Nominal | Accepted (cycles) | Reported when |
| --- | --- | --- | --- |
| Sync pad high | 110 us | 5250 .. 6350 | each of the 3 initializer pads and every byte's pad |
| First initializer pad (preamble allowed) | 110 us, up to 100 pads | 5250 .. 550000 | above 550000; a preamble is logged as a note |
| Pad low bit (initializer pads) | 44 us | 1950 .. 3050 | low between pads off range |
| Pad low bit of a byte | 0 | sampled at its centre | reads 1 |
| Data bits | 44 us | every edge within -250/+850 of the bit grid F + 2200 j (F = the pad's falling edge) | edge off grid, edge missing, edge that does not match the sampled bits |
| Bit order | LSB first | | decoded bytes differ from the bytes sent |
| Frame initializer | 3 sync pads, then byte 0's pad | | missing or extra pad (the bytes then do not decode) |
| End of a byte to the next pad | rise at the end of bit 7, or a 1 in bit 7 running into the pad | -250/+850 | pad late (a stretched bit, e.g. a FIFO underrun), frame ended early, extra bytes |
| Merged pad (bit 7 = 1) | timed from the end of the byte | 5250 .. 6350 | as above |
| Medium free before a frame | one byte (pad + 9 bits = 506 us) + latency 13 us | >= 25950 low cycles before the first pad | shorter, against any earlier activity (our answers, other nodes, the chip's own pulses) |
| Keep-busy pulse | 11 us | 300 .. 1050 | off range |
| Keep-busy gaps | not given | <= 650 (13 us) | gap after the frame or between pulses longer than that |
| Response window | 20 us * N + 13 us after the frame | line kept busy at least that long | the sender stops pulsing earlier, or gives up before the far end answers |
| Answer | sync pad, sync pad, byte, after a falling edge | the far end sends it; the program must report the byte in HOST_TX | wrong HOST_TX; bus high while the far end holds it low |
| No answer | | HOST_TX = 0x00 | otherwise |
| No response requested (T = 0) | line left free | no keep-busy pulses | any high on the line |
| Electrical | chip push-pull on `uio[0]` only | | chip drives while another node drives high (contention); `uio_oe` bits other than 0 set |
| Idle line | | | any high pulse that is not a frame (except in the carrier-sense test, where another node pulses) |

The test cases: frames of 1, 2, 3, 4..12, 13..24 and 3..9 random bytes (3 or more is streamed),
including 0x00 and 0xFF bytes, answered with ACK (0x06), NAK (0x15), a random byte, nothing, and
right after the frame instead of after a keep-busy pulse; a frame with T = 0 followed by another
frame; another node using the line while a frame waits (carrier sense); a 40-byte frame with ACK
and without answer (255 bytes with `PJDL_LONG=1`).

Streaming does not trust the pop times blindly: the test pushes entry `j` only after it has seen
the pad of the byte that frees the slot, which is no earlier than INTERFACE.md's pop time. A late
byte shows on the wire as a stretched bit and is reported.

## Is the INTERFACE.md subset legitimate?

- **Mode 1 only.** Yes. The four modes are alternative bus configurations; a mode-1 node is a
  complete PJDL node on a mode-1 bus.
- **No extended preamble** (first pad is a normal pad). Yes: the preamble is optional
  (PJON's default `SWBB_PREAMBLE = 1`). The checker still accepts one up to 100 pads.
- **No random back-off.** A deviation, documented. The spec wants "one byte + latency + a small
  random time"; the program waits 545.7 us with no random part. The fixed part is checked; the
  random part has no lower bound and cannot be checked from one sender. Two Plumb senders that
  start sensing together would collide every time; acceptable for a single-master test, and it
  should be listed as part of the subset.
- **Host builds the packet** (id, header, length, CRCs). Yes: PJDL is the data link; the packet
  format belongs to the PJON protocol layer above it.
- **Transmitter only, receives only the one-byte response.** Yes, per RULES.md: Plumb plays the
  side that drives the line; the response is the part of the exchange that comes back.
- **T is a byte.** With `T = 1 + ceil((1000 N + 389) / 834)`, the listening covers the spec
  timeout only for N <= 211. For 212..255 bytes the program cannot keep the line busy for
  20 us * N + 13 us. This is a real limit of the subset; the 255-byte run (`PJDL_LONG=1`) with no
  answer will report it.
- **No time-out inside a response.** If the far end stops mid-answer the lane hangs until a soft
  reset. Robustness, not a wire rule; not checked.
- **0x00 answer indistinguishable from no answer.** Host-reporting limit; the test avoids 0x00.

## Ambiguities and how they are resolved

1. **Bit tolerance accumulates or not.** The spec gives -5/+17 us per bit. Read as accumulating, a
   sender with 39 us bits would be valid, yet a receiver sampling at bit centres from the pad
   (as PJON's does) would misread bit 7. The checker applies the tolerance to every bit boundary
   on the nominal grid from the pad's falling edge, i.e. the receiver resynchronises at each pad
   and the edges may not drift more than -5/+17 us from it. INTERFACE.md's timing (4 extra cycles
   on bit 7) is far inside this.
2. **Pad after a 1 in bit 7.** The pad has no rising edge. Following the spec's byte format (and
   INTERFACE.md), it is timed from the end of the byte. The checker extrapolates that end from
   the sender's own bit rate (the last on-grid edge of the byte), so a slow-but-legal sender is
   not punished twice.
3. **"One byte" in the medium-free rule.** Taken as the full 10-bit byte with its sync pad:
   110 + 9 * 44 = 506 us, + 13 us latency = 519 us = 25950 cycles.
4. **Response timeout.** The spec has two statements: "up to twice the maximum expected latency"
   and "20 us * length + latency" (the latter is what PJON computes). The checker requires the
   line to be kept busy for at least the latter after the frame; listening longer than twice it
   is logged, not failed.
5. **Keep-busy cadence.** The spec says the sender keeps the line busy with keep-busy bits while
   it waits, but gives no gap. PJON pulses almost back to back. The checker allows gaps up to the
   latency, 13 us (INTERFACE.md: about 5.7 us).
6. **Where the frame ends.** With bit 7 of the last byte = 0, the end is invisible (released line
   and a sent 0 look the same); the checker uses the nominal end of the byte. The receiver must
   know the length: in PJON it is in the packet header; here the test tells the far end N.
7. **NAK value.** The PJDL spec only shows ACK = 6. NAK = 21 (0x15) is PJON's `PJON_NAK`; at the
   link layer the answer is just a byte, so the test also sends an arbitrary one.
8. **When the far end answers.** "Synchronises on the falling edge of the last high bit": PJON's
   receiver waits for a keep-busy pulse and answers after its fall. The checker answers after
   keep-busy pulse k (k = 1..), or right after the frame (k = 0; INTERFACE.md says that works).
9. **"Exclusive" tolerance.** Bounds taken inclusive; at 20 ns resolution the difference is one
   cycle.
10. **Contention.** INTERFACE.md models the bus as a wired OR. The checker reports any cycle where
    the chip's driver is on while another node drives high, low or high, since a push-pull driver
    against another driver is a short.

## Self-test

`python3 selftest_pjdl_checker.py` runs the far end against `pjdl_ref_tx.py`. Result: 31/31.

- Positive (no violation, every byte decoded, every answer delivered to the transmitter): nominal
  timing with random bytes, lengths and answers; 0x00/0xFF bytes; INTERFACE.md timing
  (2204/2202-cycle last bits); 2280-cycle bits with jittered pads; 2170-cycle bits with 5300-cycle
  pads; 6300-cycle pads; a 1 ms preamble; 400-cycle keep-busy pulses with 600-cycle gaps; another
  node's pulses before the frame; frames with no response requested.
- Negative (each reported): pad 5000 and 6500; bits 2400 and 1900; pad low 3300; MSB first; 2
  initializer pads; bit stretched 3000 (underrun); one bit 1000 late; medium free 10000 after
  another node; a foreign pulse on an idle line; keep-busy 1200 and 200; keep-busy gaps 2000; no
  keep-busy; giving up before the timeout; the sender driving during the answer; the sender
  giving up before the answer; a frame shorter and one longer than expected; keep-busy pulses
  when no response was requested.

The cocotb test could not be run against the real program (it is not on this branch). To check
the harness itself (load, host FIFO pushes, streaming, readback, Lean lockstep), it was run on
Verilator with `PJDL_PROGRAM=uart_tx.pasm` in lane 2: the lockstep stayed in step for the whole
run (about 233,000 cycles, about 8,000 cycles/s), and the test failed as it should, listing the
UART's 8..21-cycle pulses on `uio[0]` as high pulses on an idle line, with their cycle numbers.
At that speed the default run (three tests, about 3.5 M cycles) takes roughly 8 minutes; the
255-byte run adds about 25 minutes.
