# DALI checker notes

Checker for the blind trial's DALI protocol (IEC 62386). Plumb is a single-master control
device on the logic-level side of the bus; this folder is the far end, a control gear. It was
written without seeing the implementer's firmware, notes, tests, branch or PR, and without
the sigrok decoder. It used only the implementer's `INTERFACE.md`, Plumb's public docs and
test harness on `main`, and the public sources below.

## Sources

IEC 62386 itself is paywalled. The numbers come from vendor documents that quote its tables:

- [S1] Renesas R01AN4653 (RL78/G13 DALI-2 control gear driver, 2019): IEC 62386-101 Ed. 2.0
  Table 18/19 receiver bit timing, transmitter bit timing, the control gear's backward frame,
  and the corrupted backward frame of clause 9.5.2.
- [S2] Renesas R01AN5396 (RX65N DALI-2 control device, 2022): single- and multi-master
  transmitter bit timing (101 Table 17 and later), settling times (Table 18/20), which bus
  unit sends which frames (single master: 16-bit forward frames, and 24-bit when it polls
  input devices; no collision detection on backward frames), and send-twice timing.
- [S3] Renesas R01AN6524 (RL78/G23 DALI-2 input device, 2023): grey areas.
- [S4] Microchip TB3200 and the Microchip "DALI mode" UART documentation: 1200 bit/s, MSB
  first, '1' is a rising mid-bit edge, frame lengths, 5.5..10.5 ms forward-to-backward,
  at least 2.4 ms backward-to-forward.
- [S5] Beckhoff TwinCAT DALI library, "Structure data frame": stop condition at least
  2.45 ms, forward-to-backward 5.5 / 8.0 / 10.5 ms, priority settling times before a
  forward frame (13.5..14.7 ms for priority 1), send twice within 100 ms.

## What the gear model checks (`dali_gear.py`)

Each violation is reported with the cycle (20 ns at 50 MHz) where it was detected.

| Rule (`rule` name) | Check | Source |
| --- | --- | --- |
| Coding (`manchester`) | Manchester bi-phase: every bit has a mid-bit edge. A '1' is low then high and a '0' is high then low on the bus (logic level 1 = idle, no current). | S1, S4 |
| Bit timing (`bit-timing`) | Every phase between two edges of the control device's line is a half bit (366.7..466.7 us) or a double half bit (733.3..933.3 us): the single-master **transmitter** windows, Te = 416.67 us, about +-12 %. Phases outside them are reported. Decoding then goes on with the wider receiver windows (333.3..500 / 666.7..1000 us). | S1 (Table 4-18), S2 (Table 17) |
| Start bit (`start-bit`) | The frame begins with a '1'. | S1, S4 |
| Frame size (`frame-size`) | 16 or 24 data bits, MSB first. The reserved 20/32-bit and proprietary sizes are reported as violations because Plumb has no reason to send them here. | S2 |
| Stop condition (`stop-condition`) | After a frame the bus stays idle at least 2.45 ms (transmitter value) before any other frame starts. A receiver ends a frame after 2.4 ms of idle. | S1, S2, S5 |
| Settling, forward to forward (`settling-ff-ff`) | A forward frame starts at least 13.5 ms after the previous forward frame ends. | S2 Table 18, S5 |
| Settling, backward to forward (`settling-bf-ff`) | A forward frame starts at least 2.4 ms after the backward frame ends (error). Under 13.5 ms is a warning (`settling-bf-ff-13.5`; ambiguity A3). | S4; S2 |
| Collision (`collision`) | The control device does not touch the bus while the gear's backward frame is on it. | S2 (single master does no collision handling, so it must simply stay silent) |
| Pins (`pins`, in the test) | Only `uio[0]` is driven, and only low (open drain: `uio_out[0] = 0` whenever `uio_oe[0] = 1`); `uio[3:1]` never. | INTERFACE.md |
| Send twice (in the test) | The two forward frames of a send-twice command (broadcast RESET) are within 100 ms. | S2 Table 24, S5 |

The gear decodes the address and opcode of each valid frame (`decode_forward`): for 16-bit
frames (IEC 62386-102) short address, group, broadcast, broadcast unaddressed, DAPC
versus command (selector bit), the command name, the special commands (TERMINATE, DTR0,
INITIALISE ... at 0xA1..0xC9), whether the command is answered and whether it must be sent
twice; for 24-bit frames (62386-103) the device address, instance byte and opcode, or an
event frame.

The gear answers each valid forward frame by a plan the test queues:

- **valid**: start bit + 8 bits MSB first, beginning 5.5..10.5 ms after the end of the forward
  frame's last bit, with every half bit `scale x Te`, scale 0.9..1.1 (+-10 %), and optional
  per-half-bit jitter. Corners 5.5 / 10.5 ms and x0.9 / x1.1 are always run.
- **none**: no answer.
- **corrupt_spec**: the corrupted backward frame of 101 Ed. 2 clause 9.5.2 (what several
  gears answering at once look like): the start bit and 0..2 data bits, then the bus active
  (low) for 1.3..2.0 ms. [S1, S3]
- **corrupt_short** / **corrupt_long**: 7 or 9 data bits, a frame-size violation.
- **corrupt_timing**: the start bit's low phase stretched to 1.2..1.4 ms, a bit-timing
  violation.

A frame with a violation is not answered (a gear discards it).

## What the cocotb test checks (`test_blind_dali_checker.py`)

- `test_dali_random`: `DALI_N` transactions (default 12): 16-bit (two of three) and 24-bit
  frames, random bytes or real gear/special commands to random address forms. The first nine
  cover every answer kind and the timing corners; the rest are random. For each: the gear
  decoded exactly the pushed bytes with no violation; the status is 0x0A with the gear's byte
  for an answer, 0x09 with data 0x00 for none, 0x0E for each kind of corrupted answer.
- `test_dali_send_twice`: broadcast RESET twice: both decoded, status 0x09 each, the
  second frame within 100 ms of the first.
- `test_dali_missing_byte_aborts`: C = 2 with one byte pushed: status 0x01, the bus is
  released, the truncated frame is not taken as valid by the gear (its violations are
  expected and listed), and the next transaction works.
- Every cycle: RTL outputs equal the Lean model's (`plumb-golden`). `plumb-golden` has no
  batch mode, so the test batches on its side: it writes up to 50,000 input lines, reads
  the output lines back with one batch in flight, and compares runs of identical outputs as
  one string. A mismatch is reported with its cycle number. Stretches with constant inputs
  are simulated as one `ClockCycles` wait raced against any output change, and every one
  of their cycles is still sent to Lean. A wrong cycle count would show up as a divergence.
- Every cycle: the pin rules above.

The test fails on any error-severity violation, any status/data mismatch and any lockstep
divergence. Warnings are logged.

## Is the subset legitimate?

Yes. IEC 62386-101 Ed. 2 defines separate bus units. A **single-master application
controller** transmits 16-bit forward frames with the single-master timing, also 24-bit
frames if it polls input devices, and receives backward frames. It needs no collision
avoidance, detection or recovery, and no priorities: those apply to multi-master
transmitters [S2, Table 1]. The single-master transmitter has its own, wider bit timing
(366.7..466.7 us half bit versus 400..433.3 us for multi-master) [S2]. A single-master
controller is the only one on the bus by definition, so dropping collision detection is the
protocol's own subset, not a shortcut. Leaving out the multi-master timing, priorities and
collision handling means Plumb cannot share a bus with another application controller or with
input devices that send events, and the outcome should say so.

What a single-master control device still needs is covered here: the forward frames, the
settling times, receiving backward frames (including telling a corrupted one from no answer),
and send twice. The bus electrical layer (16 V, current limit, the 2 mA idle current) is out of
scope: Plumb drives the logic side of a bus interface.

## Ambiguities and choices

- **A1. Transmitter versus receiver windows.** The control device must meet the transmitter
  timing (half bit 366.7..466.7 us). A receiver accepts 333.3..500 us. The gear reports
  anything outside the transmitter windows, the stricter check. Plumb's documented timing,
  20,833 cycles = 416.66 us, is well inside.
- **A2. Where "end of the forward frame" is.** The settling time (5.5..10.5 ms) runs from
  the end of the forward frame. A receiver sees the last edge. When the last bit is a '1',
  that edge is mid-bit and the bit ends half a bit later. The gear uses the last edge plus
  one nominal Te for a final '1' and the last edge for a final '0'. [S2] says the time runs
  "from the start of stop condition measurement". INTERFACE.md also measures its window
  from the end of the last bit. The two readings differ by at most Te (0.42 ms). The
  model's answers stay inside 5.5..10.5 ms under its own reading, which is the stricter one
  for the late corner.
- **A3. Settling before a forward frame that follows a backward frame.** [S4] gives at
  least 2.4 ms after a backward frame. [S2]'s single-master table gives 13.5 ms (to 75 ms)
  before every forward frame, measured from the previous frame. The gear makes under 2.4 ms
  an error and 2.4..13.5 ms a warning. A forward frame must come at least 13.5 ms after the
  previous forward frame (error).
- **A4. Corrupted backward frame.** The spec defines it as an active phase of 1.3..2.0 ms
  after a possibly valid start [S1]. The other three corrupt kinds (wrong size, bit-timing
  violation) are frames a receiver must reject under 101's frame-size and bit-timing rules.
  The test expects status 0x0E for all four, INTERFACE.md's "bus activity that is not a valid
  backward frame". DALI treats any of these as "an answer was received" (for example
  QUERY CONTROL GEAR PRESENT is then a yes).
- **A5. Backward frames outside 5.5..10.5 ms.** A control device may accept a little more.
  INTERFACE.md listens 12.5 ms. The checker does not test answers outside the gear's
  window: the spec does not say what the control device must then report.
- **A6. Frame sizes other than 16/24.** INTERFACE.md allows C = 1..8 bytes. The test uses
  only C = 2 and 3; other sizes are reserved or proprietary in 101.
- **A7. Transaction time.** INTERFACE.md gives at most `34 ms + (8C + 1) x 0.8333 ms` and
  quotes 2,740,000 cycles for C = 3. That formula gives 2,741,650. The test waits the
  formula's value rounded up to 10,000 cycles (2,410,000 and 2,750,000), so it never enters
  configuration mode early. It does not try to detect an earlier end.
- **A8. Pre-frame idle and send-twice measurement.** The send-twice limit is measured from the
  end of the first frame to the start of the second, as [S2] Table 24 measures it from the
  stop condition.

## Self-test (`test_dali_gear_selftest.py`)

The gear runs on a wired-AND bus against `dali_ref.py`, a reference control device written
separately. It decodes backward frames by tracking mid-bit edges, where the gear classifies
phase lengths. The self-test runs at a 1 MHz tick (and one case at 50 MHz).

- 240 random 16/24-bit transactions, control-device half bits x0.9..x1.1 with +-1.5 %
  jitter, every answer kind, settling 5.5/10.5 ms and random values, gear half bits x0.9/x1.1
  and random values. Results: the gear decodes all 240 frames exactly with 0 violations. The
  reference decodes every valid answer to the right byte and measures its settling time and
  each half bit inside the transmitter windows. It sees no answer when there is none and
  rejects every corrupted answer.
- Negative cases: half bits x0.85 and x1.15, a single 480 us half bit, a missing mid-bit
  transition, a '0' start bit, a 17-bit frame, forward-to-forward 10 ms, a 2.42 ms stop
  condition, forward 1 ms after a backward frame, and the control device pulling the bus
  during the gear's answer. The gear reports each one, at the exact cycle where the spec
  places it, and does not answer an invalid frame.
- Address/opcode decoding of known frames (broadcast QUERY STATUS, short-address RECALL MAX,
  DAPC, group RESET, DTR0, broadcast unaddressed, 24-bit device/instance frames).
