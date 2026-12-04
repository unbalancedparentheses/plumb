# Blind trial: USB Power Delivery source, interface

Plumb is a USB PD **source** transmitting PD messages with BMC on the CC line at 300 kbit/s
(nominal; exactly 50 MHz / 166 = 301.2 kbit/s). The chip builds the whole packet: 64-bit
Preamble, SOP ordered set, 4b5b encoding of the message bytes, CRC-32 (computed on chip), EOP,
trailing edge, and release of the line. The host supplies only the message bytes (header and
data objects), which it builds itself (MessageID, roles, PDOs).

Clock: 50 MHz design clock, 1 cycle = 20 ns. All times below are in chip cycles.

## Programs and lanes

| Lane | Program (`firmware/programs/`) | Job |
| --- | --- | --- |
| 1 | `blind_usb_power_delivery_sop.pasm` | Preamble + SOP bits (no pins); GoodCRC bit slicer if requested |
| 2 | `blind_usb_power_delivery_phy.pasm` | BMC transmitter on CC |
| 3 | `blind_usb_power_delivery.pasm` | host FIFO, CRC-32, 4b5b, EOP (uses the shared codec) |
| 0 | `blind_usb_power_delivery_rx.pasm` (optional) | GoodCRC check, only for reception (see below) |

Load each program at address 0 of its lane (`0x1` Write IMEM, words from `firmware/plumb_asm.py`),
then enable lanes 1, 2, 3 together: lane enable mask `0b1110` (`0x2` command). The pin and event
crossbars stay at their reset (identity) setting.

## Pins

| Pad | Direction | Signal |
| --- | --- | --- |
| `uio[0]` (`uio_out[0]`, `uio_oe[0]`) | output, tri-state | **CC**. `uio_oe[0] = 1` while the chip drives a frame, `uio_out[0]` = CC level (1 = high, 0 = low). `uio_oe[0] = 0` (Hi-Z) when idle. |
| `uio[1..7]` | none | never driven (`uio_oe = 0`); `uio_out[1..3]` stay 0 |
| `uo_out[7:0]` | output | not used by the program (all 0 while running); in `cfg_mode` the host readback byte |
| `ui_in[7:5]` | input | host SPI (`cfg_mode`, `cfg_sclk`, `cfg_mosi`) as in docs/ISA.md section 5 |
| `uio_in[0]` | input | CC from the far end, read only when GoodCRC reception is requested (below) |
| other `uio_in`, `ui_in[4:0]` | input | ignored |

Note: in `cfg_mode = 1` the chip forces `uio_oe = 0` and the lanes pause, so the host must not
enter `cfg_mode` while a frame is on the wire. Push the bytes that do not fit the FIFO with live
streaming (`stream_en = 1`, `0x5` pushes with `cfg_mode = 0`).

## Host protocol (lane 3 host FIFO, `0x5` Push Host RX Byte with lane = 3)

1. `N` = number of message bytes = 2 (header) + 4 x NumDataObjects. 2 <= N <= 123.
2. The `N` message bytes in wire order: header low byte, header high byte, then each 32-bit data
   object little endian (low byte first).

The frame starts as soon as `N` is in the FIFO while lanes 1-3 run. The FIFO is 4 deep, so
`N` and message bytes 0, 1, 2 can be queued before the lanes run (or between frames); bytes 3
onwards must be streamed while the frame is sent.

Timing of the frame, with `t = 0` the first cycle the lanes run with `N` in the FIFO (for a
frame after the first one, `t = 0` is the first running cycle after the host queued `N`; the
idle loop adds 0 to 2 cycles, so `t0` below is 34, 35 or 36):

- `t0 - 28` (= `t = 6` for the first frame): CC driven low (`uio_oe[0] = 1`, `uio_out[0] = 0`).
- `t0 = 34`: first edge (rising), the start of Preamble bit 0. Bit `j` (j = 0, 1, ...) starts
  at `t0 + 166 j` with an edge; a 1 has a second edge at `t0 + 166 j + 83`; a 0 has none.
- Message byte `k` (0-based) is taken from the FIFO at about `t0 + 166 (83 + 10 k) + 20`.
  For `k >= 3` the host must complete the push of byte `k` inside
  `[t0 + 166 (53 + 10 k) + 100, t0 + 166 (83 + 10 k)]` (after byte `k - 3` has left the FIFO,
  before byte `k` is needed). The checker of the trial pushes it starting at
  `t0 + 166 (68 + 10 k)` (a streamed push is 64 cycles in `encode_stream_spi_word_cycles`).
  If a byte is late the program waits for it and the wire bit is stretched (the frame is then
  invalid); there is no abort.

## Bits on the wire (USB PD 3.0 chapter 5)

Bit order and content, `B = 84 + 10 N + 45` bits in all:

1. Preamble: 64 bits `0, 1, 0, 1, ..., 0, 1` (starts with 0, ends with 1). Not 4b5b coded.
2. SOP: Sync-1, Sync-1, Sync-1, Sync-2 (5b `11000`, `11000`, `11000`, `10001`).
3. For each message byte, low nibble then high nibble, each as its 4b5b symbol (Table 5-1).
4. CRC-32 over the N message bytes (poly 04C11DB7, init FFFFFFFF, reflected, complemented:
   the same value as `zlib.crc32`), sent as 4 bytes little endian, each byte as low nibble then
   high nibble 4b5b symbols.
5. EOP (`01101`).

Every 5-bit symbol is sent least significant bit first, where the table writes the symbol as
`c4 c3 c2 c1 c0` (for example Sync-1 `11000` goes out as 0, 0, 0, 1, 1).

BMC: 166 cycles per bit, 83 per half bit, every edge exactly on the 83-cycle grid that starts
at `t0`. The level before `t0` is low, so the first Preamble edge rises.

## End of frame

- Trailing edge at `t0 + 166 B` (the start edge of a bit that is never sent).
- If it leaves CC low: CC stays low and is released (`uio_oe[0] = 0`) at trailing edge + 104.
- If it leaves CC high: CC stays high for 166 cycles, goes low at trailing edge + 166, and is
  released at trailing edge + 268.
  (tHoldLowBMC >= 1 us = 50 cycles, tEndDriveBMC <= 23 us = 1150 cycles.)
- After release the next frame may start as soon as the host queues the next `N`. The program
  does not enforce tInterFrameGap (25 us); the host spaces frames.

## What the program reports

- Lane 2 `HOST_TX` = number of frames sent since the lanes were enabled (mod 256), written when
  CC is released. Read it with `0x7` Select Readback Lane = 2 and `cfg_mode = 1` (`uo_out`).
- GoodCRC reception: see the next section (lanes 0 and 1, opt-in per frame).

## GoodCRC reception (optional, added after the first version of this file)

The transmit behaviour above does not change. Reception is opt-in per frame, so a host that
never asks for it sees exactly the transmitter described above.

Setup (once, in `cfg_mode`):

- Load `firmware/programs/blind_usb_power_delivery_rx.pasm` into lane 0 and enable all four
  lanes: lane enable mask `0b1111` (lanes 1-3 load as above).
- Input crossbar: route lane 1's four logical inputs to `uio_in[0]`: `0x4` Set Input Crossbar
  with `log_in = 4, 5, 6, 7` and `phys_src = 8` (four commands). Lane 0's inputs are not used.

Per frame: push one byte (any value) into **lane 1's** FIFO (`0x5`, lane = 1) before the
frame's SOP has been sent (simplest: together with `N`, before the lanes run). Lane 1 takes it
at the end of the SOP; with no byte there, lane 1 goes back to idle as in the TX-only case.

What happens:

1. The end of our frame is detected inside the chip at trailing edge - 2. Lane 0 then sets its
   `HOST_TX` to `0xFE` (reply awaited).
2. `uio_in[0]` is read as CC while `uio_oe[0] = 0`. What the far end model puts on `uio_in[0]`
   while the chip drives CC does not matter, nor does the idle level between frames.
3. The receiver resyncs on every bit-start edge and samples the level 115 to 118 cycles after
   it; a level change by then is a 1. This works for far-end bit times of about 125 to 225
   cycles (the spec's 270-330 kbit/s is 151-185 cycles). It looks for the end of an SOP (the
   last two bits of Sync-1 and all of Sync-2, after a Preamble), then reads 12 data symbols
   and expects EOP as symbol 13. It does not check the Preamble length or the first K-codes.
4. The 12 symbols are decoded 4b5b to 6 bytes (header + CRC-32) and the CRC-32 residual is
   checked on chip.
5. Lane 0 `HOST_TX` result:
   - `0x00`..`0x0F`: a frame of exactly 2 bytes (header with NumDataObjects = 0, i.e. a control
     message such as GoodCRC) with a correct CRC-32 and EOP. The value is header bits 11..8:
     `MessageID << 1 | PortPowerRole`. The host compares the MessageID with the one it sent
     (and PortPowerRole = 0 for a sink). The message type itself is not checked on chip.
   - `0xFF`: no valid reply: wrong CRC, no EOP where expected (the frame is longer or shorter
     than 2 bytes), edges stopping mid-frame, or no SOP at all within 51,200 cycles (1.02 ms)
     of the end of our frame. A 5b code that is not in the table is not rejected by itself; it
     decodes to some nibble and the CRC fails.
6. Timing: lane 0 writes the result when it has seen EOP (good frame) or when lane 1 gives up:
   256 cycles after the last edge once an SOP was found, or 51,200 cycles after the end of our
   frame if no SOP came (stray edges that never form an SOP restart that wait). Lane 1 is busy
   until then.

Rules for the host when reception is requested: do not enter `cfg_mode` (readback, pushes in
`cfg_mode`) until the reply has ended plus 600 cycles, or 52,000 cycles after our frame if no
reply comes, because `cfg_mode` pauses the lanes; and do not queue the next frame's `N` before
that either. Then read lane 0's `HOST_TX` (`0x7` with lane 0, `cfg_mode = 1`).

## Example

Source_Capabilities, one Fixed PDO 5 V 3 A, MessageID 0, PD 3.0, source, DFP:
header `0x11A1`, PDO `0x0001912C`; host pushes `06 A1 11 2C 91 01 00`.
