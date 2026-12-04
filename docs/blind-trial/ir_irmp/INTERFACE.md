# ir_irmp: interface (implementer)

Plumb is an **infrared remote-control transmitter**. It produces the demodulated signal a
TSOP-style IR receiver module would output (active low), and the modulated carrier for an IR LED.

Protocols supported (chosen by the implementer):

| `proto` | Protocol | Frame |
| :-: | --- | --- |
| 0 | **NEC** (also NEC extended/16-bit address: the host supplies all 32 bits) | 9 ms mark, 4.5 ms space, 32 pulse-distance bits, stop mark |
| 0 with `nbits = 0` | **NEC repeat frame** | 9 ms mark, 2.25 ms space, stop mark |
| 1 | **Samsung32** | 4.5 ms mark, 4.5 ms space, 32 pulse-distance bits, stop mark |
| 2 | **Sony SIRC** (12, 15 or 20 bits) | 2.4 ms mark, then per bit 0.6 ms space + 0.6 ms (0) or 1.2 ms (1) mark |
| 3 | **Philips RC-5** (14 bits: S1, S2, T, 5 address, 6 command) | Manchester, 1.778 ms per bit |

All four need two lanes. Lanes 2 and 3 are free, but must not use `EVTOUT` (the two IR lanes
use the shared event bus).

## Programs and lanes

| Lane | Program | Role |
| :-: | --- | --- |
| 0 | `firmware/programs/blind_ir_irmp.pasm` (62 words) | encoder: reads frames from **lane 0's host FIFO** |
| 1 | `firmware/programs/blind_ir_irmp_mod.pasm` (44 words) | timing and modulation: drives both output pins |

Load both, keep the default (identity) crossbar, enable both lanes at once with
`make_lane_en_cmd(0b0011)`. No other configuration.

## Pins (default crossbar)

| Pin | Signal | Polarity / idle |
| --- | --- | --- |
| `uo_out[4]` (lane 1 pin 0) | demodulated IR, as a TSOP receiver outputs it | **low = mark** (carrier burst), high = space; idles **high** |
| `uo_out[5]` (lane 1 pin 1) | modulated carrier for an IR LED driver | **high = LED on**; low during spaces and when idle |

Notes:

- Both are push-pull outputs (lane 1 `outOe` = 1 on both). `uo_out[3:0]`, `uo_out[7:6]` are
  not used (lane 0 drives no pins).
- After reset and until lane 1 runs, `uo_out[4]` is 0; it goes high on the first cycle lane 1
  executes (its first instruction). Ignore it before the lanes are enabled.
- While `cfg_mode = ui_in[7] = 1`, `uo_out` shows the readback register, not the pins, and the
  lanes are paused. Samples taken while `cfg_mode = 1` are not the IR signal. Use streaming mode
  (`make_stream_en_cmd(True)`, then pushes with `cfg_mode = 0`) to feed bytes without touching the
  outputs, or drop the samples taken during configuration.

## Host interface: one frame

Push to **lane 0's FIFO** (`make_host_rx_cmd(0, byte)`), in this order:

1. **Header byte**: `proto << 6 | nbits`, `nbits` = number of frame bits, 0..63.
2. **Payload**: `ceil(nbits / 8)` bytes holding the frame bits **in the order they go on the wire**:
   the first bit sent is bit 0 of the first payload byte, the 9th is bit 0 of the second, and so on.
   Unused high bits of the last byte are ignored.

What the frame bits are, per protocol:

| Protocol | Header | Payload (wire order = LSB first) |
| --- | --- | --- |
| NEC | `0x20` (`nbits` = 32) | 4 bytes: address, ~address (or address high byte), command, ~command; each LSB first, exactly as NEC sends them |
| NEC repeat | `0x00` | none |
| Samsung32 | `0x60` | 4 bytes, same as NEC (e.g. custom, custom, data, ~data) |
| SIRC-12 | `0x8C` | value `cmd7 \| addr5 << 7` as 2 bytes little-endian (`v & 0xFF`, `v >> 8`); command LSB first, then address |
| SIRC-15 | `0x8F` | value `cmd7 \| addr8 << 7`, 2 bytes little-endian |
| SIRC-20 | `0x94` | value `cmd7 \| addr5 << 7 \| ext8 << 12`, 3 bytes little-endian |
| RC-5 | `0xCE` | the 14 code bits in wire order: with `c = S1 << 13 \| S2 << 12 \| T << 11 \| addr5 << 6 \| cmd6` (S1 = 1; S2 = 1, or the inverted command bit 6 for RC-5X), wire bit `i` = `(c >> (13 - i)) & 1`, packed as `t = Σ bit_i << i`, sent as `t & 0xFF`, `t >> 8` |

Example RC-5: S1 = 1, S2 = 1, T = 0, address 5, command 0x35: `c = 0x3175`, `t = 0x2BA3`,
push `0xCE, 0xA3, 0x2B`.

Other `nbits` values are accepted (any 0..63) and encoded with the same bit rules; for NEC and
Samsung `nbits = 0` gives the leader and stop mark only (the NEC repeat frame).

FIFO rules (the FIFO is 4 bytes deep; a push into a full FIFO is dropped):

- Lane 0 pops the header within 3 cycles of it reaching the head of the FIFO, when it is idle.
  So a header plus up to 3 payload bytes can be pushed back to back.
- An NEC or Samsung frame is 5 bytes: push the header and 3 bytes, run at least 10 cycles, then
  push the last byte. Payload byte `k` is read when its first bit starts (byte 1 after the 8th bit,
  more than 9 ms later), so there is plenty of time; it must be in the FIFO by then.
- Push exactly `ceil(nbits / 8)` payload bytes. The byte after them is taken as the next header.
- The next frame may be pushed while a frame is being sent; it waits for the gap (below).

## Timing (50 MHz, 20 ns per cycle)

Every frame is a sequence of **units** of one protocol-dependent length; each unit is a mark or a
space, and every edge of `uo_out[4]` is on a unit boundary (exact, no jitter):

| Mode (protocols) | Unit (cycles) | Unit (µs) | Carrier period (cycles) | Carrier | LED high per period |
| --- | --: | --: | --: | --- | --: |
| NEC, Samsung32 | 28,130 | 562.6 | 1,339 (21 per unit) | 37.34 kHz | 440 cycles (33 %) |
| SIRC | 30,011 | 600.22 | 1,250 (24 per unit) | 40.00 kHz | 440 cycles (35 %) |
| RC-5 | 44,459 | 889.18 | 1,389 (32 per unit) | 36.00 kHz | 440 cycles (32 %) |

Durations in units (M = mark, S = space; the cycle count is the number of units times the unit):

| Protocol | Leader | Bit 0 | Bit 1 | After the last bit |
| --- | --- | --- | --- | --- |
| NEC | 16 M (9.002 ms), 8 S (4.501 ms) | 1 M, 1 S | 1 M, 3 S (1.688 ms) | 1 M (stop) |
| NEC repeat | 16 M, 4 S (2.251 ms) | | | 1 M (stop) |
| Samsung32 | 8 M (4.501 ms), 8 S | 1 M, 1 S | 1 M, 3 S | 1 M (stop) |
| SIRC | 4 M (2.401 ms) | 1 S, 1 M | 1 S, 2 M (1.200 ms) | |
| RC-5 | none | 1 M, 1 S | 1 S, 1 M | |

(For NEC and Samsung each bit's mark comes first and its space follows; the stop mark closes the
last bit's space. For SIRC each bit is a space then its mark; the leader is followed by the first
bit's space. RC-5 is Manchester: adjacent halves of the same level merge into 2-unit marks or
spaces.)

Carrier on `uo_out[5]`: during a mark the LED pin is high for 440 cycles at the start of each
carrier period and low for the rest. Each mark starts with a rising edge of `uo_out[5]` on the
same cycle as the falling edge of `uo_out[4]`. Where a mark continues into the next unit, the
carrier period across the boundary is 11 cycles longer (its low part). During spaces and idle
`uo_out[5]` is low. Marks end, and spaces start, with `uo_out[4]` rising on a unit boundary;
`uo_out[5]` is already low then.

Frame start and gaps:

- Lane 1 plays units all the time (spaces when idle, in the mode of the last frame; NEC after
  reset). A new frame starts at the next unit boundary after lane 0 has read the header (at most
  one unit plus about 10 cycles), with one extra space unit in the new mode, then the leader.
  So the first mark of a frame starts 1 to 2 units (of the new protocol) after the header is
  popped (RC-5: one unit later still, as its first half-bit is a space).
- After the last unit of a frame there are **72 space units** (NEC 40.5 ms, SIRC 43.2 ms, RC-5
  64.0 ms) before the next header is read, so consecutive frames are at least 73 units apart
  (last edge to next leader). For standard NEC this gives a frame period of about 108.6 ms.
  Repeat timing beyond that is up to the host (push the next frame later).

## Status to the host

None. The host can tell a frame has been taken by watching the FIFO drain; there is no
`HOST_TX` report.

## Worked example: NEC address 0x00, command 0x16

Push `0x20, 0x00, 0xFF, 0x16` (cfg mode), enable lanes 0 and 1, then push `0xE9`. On
`uo_out[4]`, after 2 units of idle: low 450,080 cycles, high 225,040, then for each of the 32 bits
low 28,130 and high 28,130 (0) or 84,390 (1), then low 28,130 (stop), then high.
