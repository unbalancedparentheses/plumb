# DALI control device on Plumb: interface

Program: `firmware/programs/blind_dali.pasm` (64 words). Plumb is the DALI **control device**
(IEC 62386-101/102): it sends forward frames and receives backward frames, single master.

## Lane and pins

- **Lane 2**, loaded at addresses 0..63 (command `0x1`, lane 2). Enable only lane 2:
  lane-enable mask `0b0100` (command `0x2`).
- **Crossbars: reset identity, do not reprogram.** Lane 2 logical pin 0 is the bidirectional
  pad **`uio[0]`**: output `uio_out[0]`, enable `uio_oe[0]`, input `uio_in[0]`.
- `uio[0]` is the **logic-level DALI bus line**, wired-AND, idle high:
  - `1` = bus idle / high (no current), `0` = bus active / low.
  - The chip is open drain: `uio_out[0]` is always `0`; `uio_oe[0] = 1` pulls the line low,
    `uio_oe[0] = 0` releases it. An external pull-up (or the far-end model) makes it `1`.
  - The chip reads the line on `uio_in[0]`. Far end (control gear) model:
    `uio_in[0] = 0` if `uio_oe[0] = 1` (chip pulls low) **or** the gear pulls low, else `1`.
- The program uses the shared codec's NRZI decoder (`CODEC_NRZI_DEC`) as an edge detector while
  it receives. Lanes 0, 1 and 3 must not use the codec at the same time (lanes 0 and 1 would win
  arbitration and lane 2 would get their answer). The checker setup runs lane 2 alone.
- No other pin is used. `uio[3:1]` are never driven. The pin capture signal `uio0`
  (`test/pin_capture.py`) is this bus level.
- While the host is in configuration mode (`ui_in[7] = 1`) the chip drives no `uio` pad, so the
  line reads idle (high). See "Host rules" below.

## Timing (50 MHz clock, 20 ns per cycle)

| Item | Cycles | Time |
| --- | --: | --: |
| Half bit (Te) | 20,833 | 416.66 us |
| Bit | 41,666 | 833.32 us (1200.02 bit/s) |
| Forward frame, C bytes: start bit + 8C data bits | (8C + 1) x 41,666 | 16-bit: 14.17 ms |
| Stop condition (line released, high) after the last bit | from cycle 41,662 of the last bit | |
| Backward-frame window, from the end of the forward frame's last bit | ~625,000 | 12.5 ms |
| Guard after the transaction, before the status is published | 460,544 | 9.21 ms |

Encoding: Manchester (bi-phase), **MSB first**. A `1` is low in the first half and high in the
second (rising edge mid-bit); a `0` is high then low (falling edge mid-bit). The start bit is a
`1`. Between frames, and after the last bit, the line is idle high (stop condition, at least
2 bit times; the next forward frame is at least 9.2 ms after the previous transaction ends).

Every transmitted edge lies on the 20,833-cycle half-bit grid measured from the start bit's
falling edge (bit k starts at k x 41,666 cycles, its mid-bit edge at k x 41,666 + 20,833). The
final release that ends the last bit comes 4 cycles (80 ns) early.

Backward frame reception (8-bit, start bit + 8 data bits MSB first, then idle): the start is the
first falling edge in the window; every mid-bit edge re-synchronises the decoder, so any half-bit
length from about 0.8 Te to 1.4 Te (well beyond DALI's +-10 %) is accepted. The line must be high
1.5 Te after the last mid-bit edge (stop condition). The gear may start its backward frame any
time in the 12.5 ms window (DALI: 5.5 ms to 10.5 ms after the forward frame; the window is
measured from the end of the last forward bit, not from the end of the stop condition).

## Host protocol

Host-to-lane bytes go into lane 2's FIFO with command `0x5` (lane 2), in configuration mode or
in streaming mode. Per transaction:

1. Push **C**, the number of frame bytes: **2** for a standard 16-bit forward frame (address
   byte, opcode/data byte), **3** for a 24-bit forward frame. Allowed: 1..8.
2. Push the **C frame bytes**, first byte (address byte) first. Each byte is sent MSB first.
   Push them in the same configuration session as C (the FIFO is 4 deep, so C = 2 or 3 fits);
   the frame starts as soon as the lane reads C, and a byte that is not in the FIFO when it is
   needed aborts the frame.
3. Leave configuration mode and **do not enter it again until the transaction is over**:
   at most `34 ms + (8C + 1) x 0.8333 ms` after the lane reads C (C = 2: 48.2 ms,
   2,410,000 cycles; C = 3: 54.8 ms, 2,740,000 cycles). Entering configuration mode pauses the
   lane and releases the bus, which would corrupt a frame in flight.
4. Read the lane 2 host byte (command `0x7` with lane 2, then `uo_out` in configuration mode):
   the **status**:

   | Status | Meaning | Data byte (step 5) |
   | --- | --- | --- |
   | `0x00` | busy (transaction still running; written when C is read) | |
   | `0x01`..`0x08` | forward frame aborted: a frame byte was missing; the value is the number of bytes not sent. The bus was released at once. | undefined |
   | `0x09` | no answer: the line stayed idle for the whole 12.5 ms window | `0x00` |
   | `0x0A` | backward frame received | the backward frame's byte |
   | `0x0E` | bus activity in the window that is not a valid backward frame (framing error, collision; DALI treats this as "an answer was received") | undefined |

5. Push **one fetch byte** (any value) to lane 2. Within 10 cycles of running, the lane 2 host
   byte becomes the **data byte**. Read it the same way.
6. The lane is now waiting for the next C. **Every transaction needs the fetch byte**, whatever
   the status; otherwise the next C is taken as the fetch byte.

A transaction always listens for a backward frame, also after commands that have no answer (the
status is then `0x09`). DALI "send twice" configuration commands are two transactions; the gap
between the two forward frames is then 21.7 ms + host time (DALI requires both within 100 ms).

## Example (cocotb, as in `test/test_plumb.py`)

```python
await h.load_pasm(2, "blind_dali.pasm")
await h.send_cmd(make_lane_en_cmd(0b0100))
for b in (2, 0xFF, 0x90):              # C = 2, broadcast QUERY STATUS (0xFF 0x90)
    await h.send_cmd(make_host_rx_cmd(2, b))
# run >= 2,410,000 cycles with the gear model on uio_in[0] (ui_in = 0x00)
status = await h.read_host_tx(2)       # 0x0A, 0x09, 0x0E or 0x01..0x08
await h.send_cmd(make_host_rx_cmd(2, 0x00))   # fetch
# run >= 10 cycles
data = await h.read_host_tx(2)
```
