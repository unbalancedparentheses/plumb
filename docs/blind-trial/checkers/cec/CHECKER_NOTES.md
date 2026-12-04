# HDMI CEC checker: notes

## Sources

- HDMI Specification 1.3a, Supplement 1 "Consumer Electronics Control (CEC)", sections CEC 5
  (signalling and bit timing, Figures 3 to 5), CEC 6 (frame and block structure, EOM, ACK,
  header), CEC 7 (re-transmission, flow control, line error handling) and CEC 9 (arbitration,
  signal free time, Table 4). The copy used is the public course copy of the HDMI 1.3 spec with
  its CEC supplement. The 1.4 supplement keeps these line timings; nothing below depends on a
  1.4-only feature.
- The implementer's `INTERFACE.md` (pins, loading, how bytes are supplied, the status codes). Not
  seen: the firmware, the implementer's notes and tests, the `blind/cec` branch, PR #40, and any
  sigrok decoder source.

All times are chip cycles at 50 MHz (1 ms = 50,000 cycles).

## Rules the model checks

The checker sees two signals each cycle: the line (wired-AND of everyone) and the chip's own
pull-down (`uio_oe[0]`). Rules about what the chip *sends* are checked on its pull-down, so a
second initiator or the follower driving the line at the same time cannot hide or fake a chip
error. Rules about what is *on the line* (what any follower would decode) are checked on the
line. Each violation is recorded with its cycle and a rule id.

| Rule id | Rule | Spec |
| --- | --- | --- |
| `dut.sft` | Before its start bit the chip waited at least the signal free time, counted from the falling edge of the final bit of the previous frame on the line: 7 nominal bit periods (16.8 ms) if the chip sent that frame successfully, 3 (7.2 ms) if its previous attempt failed, 5 (12 ms) if another initiator sent it, or (first frame) since the start of the run. Also: the line must not already be low when the chip starts. | CEC 9.1, Table 4 |
| `dut.start_low` | Start bit low 3.5 .. 3.9 ms | Figure 3 (a) |
| `dut.start_period` | Start bit falling edge to first data bit falling edge 4.3 .. 4.7 ms; a start bit must be followed by a data bit | Figure 3 (b) |
| `dut.bit_low` | Every data bit low either 0.4 .. 0.8 ms (logical 1) or 1.3 .. 1.7 ms (logical 0) | Figure 4 T1, T2, T5, T6 |
| `dut.bit_period` | Falling edge to falling edge 2.05 .. 2.75 ms | Figure 4 T7, T8 |
| `dut.ack_release` | The ACK bit is sent as a logical 1 (released by 0.8 ms, so the line is free across the safe sample window 0.85 .. 1.25 ms for the follower) | CEC 6.1.2, Figure 5 |
| `dut.must_stop` | No further bit after: the ACK of a block with EOM = 1 that was acknowledged; a NACK (directed: ACK read 1; broadcast: ACK read 0); a bit sent as 1 that reads 0 at the sample point (lost arbitration in the initiator address, bus error after it) | CEC 6.1.1, 6.1.2, 7.1, 9 |
| `dut.truncated` | The chip stopped with no cause: e.g. an acknowledged block with EOM = 0 and nothing after it | CEC 5.2.2, 6.1.1 |
| `line.start_low`, `line.start_period` | Start bit validated by the follower on the line (same windows) | CEC 5.2.1 |
| `line.bit_period` | Data bit periods on the line within 2.05 .. 2.75 ms (a shorter one is what a follower would answer with an error notification) | Figure 4, CEC 7.4 |
| `line.after_end` | A block starts after the frame ended (EOM acknowledged or NACK) | CEC 6.1.1 |
| `line.truncated` | The line goes idle in the middle of a block, or after an acknowledged EOM = 0 block | CEC 5.2.2 |
| `line.length` | More than 16 blocks | CEC 6 |
| electrical (test) | `uio[0]` is never driven high (open drain), and no other `uio` pin is driven | INTERFACE.md, open drain |

Decoding, done by the follower from the line: start bit, then each bit sampled at the nominal
1.05 ms after its falling edge; 8 information bits MSB first, EOM, ACK; the header's destination
selects the ACK sense. Its own asserted ACK (Figure 5): low from the cycle after the bit's
falling edge (T1 <= 0.35 ms) until 1.5 ms (T6 .. T7 = 1.3 .. 1.7 ms).

Acknowledgement, chosen by the test per block: for a directed frame to the follower's address
(0, the TV) it acknowledges every block except the ones listed in `nack_blocks`; it never
acknowledges a frame addressed to another device. For a broadcast frame (destination 15) it does
nothing to accept and pulls the ACK bit to 0 to reject the blocks in `reject_blocks`
(the broadcast inversion, CEC 6.1.2).

Second initiator: `CecInitiator` with `start_on_line_fall` starts its own start bit one cycle
(20 ns) after it sees the chip's falling edge, the closest a real device can get to a
simultaneous start, then sends its own frame at nominal timing (4.5 ms, 2.4 ms) and follows the
same arbitration rule (stop when a bit sent as 1 reads 0).

The test also checks, per message: the bits the chip sends equal the message (8 data bits MSB
first, EOM = 1 only on the last block, ACK = 1); the follower decodes the expected bytes; the
status read from HOST_TX equals the test's expectation **and** the status the checker derives
from the wire alone (`DutFrame.expected_status`: 04 done, 03 NACK before the last block, 09 NACK
on the last block, 01 a 1 read back as 0, 32 the final EOM read back as 0).

Advisory only (logged as notes, not failures): the signal free time going above the upper bound
of its Table 4 row (`< 10`, `< 7`, `< 5` periods). See ambiguity 2.

## Self-test

`selftest_cec_model.py` runs the model against the reference initiator on the event-driven bus,
at full ms-scale timing (28 checks, under a second):

- clean frames give no violation, the right decoded bytes, and a wire-derived status equal to
  the reference initiator's own result: directed poll, 16-block directed, NACK in the middle,
  NACK on the last block, absent destination, broadcast accepted (with a directed NACK policy set,
  which must not apply), broadcast rejected in the middle and on the last block, arbitration lost
  on the second address bit and won on the fourth, every timing at both ends of its window, two
  frames 7 periods apart (SFT measured as exactly 840,000 cycles), and the follower's own ACK
  timing;
- each planted fault is reported under its rule: start bit low short and long, start period
  long, 1 too long, 0 too short, bit period too short and too long, ACK held low 1.5 ms, no EOM
  on the last block, EOM = 1 on the header of a 2-block frame, continuing after a NACK,
  continuing after losing arbitration, SFT of 6 periods after its own frame, starting while
  another frame is on the line; and a violation is reported at its exact cycle.

Result at commit time: 28/28 pass.

The cocotb bench itself was checked on the real RTL with a throwaway probe program
(`probe/`, see README.md): a fixed all-ones frame passes with the Lean lockstep on (7.3 M cycles
bit-exact), and the same program, run against a second initiator that wins the first bit, is
flagged with `dut.must_stop` at the cycle of every extra bit, a too-short bit period on the line,
and a status mismatch.

## Is the subset legitimate?

The implementer's program is an initiator only: no receive, no error-notification detection,
retries left to the host.

- **Initiator only, no receive.** The trial's rules give Plumb the side that drives the line,
  and on CEC that is the initiator; every CEC rule about the initiator's waveform (bit timing,
  start bit, EOM, releasing for ACK, signal free time, arbitration, stopping on NACK) is
  exercised. A real CEC device is also a follower (it must acknowledge frames addressed to it,
  CEC 6.1.2), so this is a **subset**, not the full device. It is a legitimate, clearly bounded
  subset under RULES.md ("subset ... on a stated, documented subset").
- **No error-notification detection.** CEC 7.4 makes detecting spurious pulses the followers' job
  ("It is the responsibility of all devices acting as followers..."), and says the initiator
  *should* stop after an error notification. A notification (line low 1.4 .. 1.6 bit periods)
  that lands on a bit the chip sends as 1 reads back 0 at the sample point, so the chip already
  stops with status 01; one that lands on a 0 bit goes unnoticed until the next 1. That is a
  "should", and the checker never sends a notification, so it is not tested. Acceptable for a
  subset, worth stating in the results.
- **Retries by the host.** CEC 7.1 says re-transmission "shall be attempted at least once" and up
  to 5 times. The program reports the failure and the host pushes the message again; the program
  waits at least 7 bit periods, which meets the 3-period minimum of a retry. The device as a
  whole (host + chip) can meet 7.1; the program alone does not retry. The arbitration test does
  one host retry.

## Ambiguities and choices

1. **Where the signal free time starts.** CEC 9.1: "the time since the start of the final bit of
   the previous frame". The checker measures from the falling edge of the final bit on the line
   (any device). INTERFACE.md says Plumb counts 16.9 .. 17.2 ms of line-high time after it takes
   byte 0, restarting when it sees the line low; that is always at least as long as the spec's
   measure, so the two readings cannot disagree against Plumb. For the first frame after reset
   there is no previous frame; the checker requires 5 periods (new initiator) since the start of
   the run.
2. **Upper bounds in Table 4** (`>= 7 and < 10`, etc.). They give retries and new initiators
   priority over a device that just sent; a device that waits longer only loses priority, it
   cannot collide. Also the measured free time includes however long the host took to queue the
   next message (in this test about 7 periods: the checker waits for the frame to end, reads the
   status, then pushes). So upper-bound overruns are notes, not failures. Plumb always waits the
   7-period figure, also after a failure (the 3-period row) and after another initiator's frame
   (the 5-period row): it never takes the priority the table gives it, which is allowed.
3. **"Nominal data bit periods"** in Table 4: the checker uses 2.4 ms per period (7 periods =
   840,000 cycles), not the 2.05 ms minimum.
4. **Bus error vs arbitration.** CEC 9 limits arbitration to the initiator address bits; a 1
   read as 0 later is the third re-transmission condition of CEC 7.1. Both stop the frame, and
   the interface reports both as 01; the checker logs a note when it happens after bit 4.
5. **Maximum length.** CEC 6 says "maximum message size (opcode block plus operand blocks) is
   16 * 10 bits", which read literally excludes the header. The checker takes the usual reading,
   16 blocks including the header (also the interface's 1..16 bytes), and the 16-block test sends
   exactly that.
6. **The follower's ACK start.** Figure 5 gives only a latest response time (0.35 ms); the
   follower pulls the line one cycle after the falling edge, while the initiator still holds it
   low, so the line shows one continuous low.
7. **Simultaneous start.** The spec does not say how close two start bits must be to count as a
   collision. The test uses one cycle (20 ns). A second initiator that started noticeably later
   would see the line busy and should defer; the checker flags the chip if it ever starts while
   the line is low.
8. **Competing initiator timing.** It uses nominal 4.5 / 2.4 ms while Plumb uses 4.547 / 2.396 ms,
   so during the header the two sets of falling edges drift apart by up to about 3,000 cycles
   (60 us). That is within what two spec-conforming devices may do; the checker measures the chip
   on its own pull-down, so the drift does not affect the chip's timing checks.
9. **Error notification vs start bit.** An error notification (3.36 .. 3.84 ms low) overlaps the
   start bit low window (3.5 .. 3.9 ms). Not exercised.
10. **Interface contract, not spec.** "Stop after the first failing bit", the status codes, the
    streaming schedule and "one message at a time" come from INTERFACE.md. The spec does not
    forbid continuing after a NACK (CEC 7.1 only says the frame is lost); the checker treats
    continuing as a violation because both the interface and common sense (the frame will be
    re-sent) say so.

## Lockstep and run time

See README.md. Every chip cycle is compared with the Lean golden model, including the cycles the
RTL is fast-forwarded through (their outputs are known to be unchanged, because the
fast-forward wakes on any output change, and are compared with Lean line by line).
