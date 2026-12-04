# HDMI CEC initiator on Plumb: interface

Program: `firmware/programs/blind_cec.pasm` (64 words). Role: CEC **initiator** on the single
open-drain CEC line. It sends one message at a time (start bit, header block, data blocks, each
block 8 data bits MSB first + EOM + ACK), reads each block's ACK bit, checks every bit it sends as
1 reads back as 1 (arbitration), and reports the result to the host. It does not receive messages.

All times are in chip cycles at 50 MHz (1 cycle = 20 ns, 1 ms = 50,000 cycles).

## Lane and pins

| What | Value |
| --- | --- |
| Lane | **lane 2** only (`lane_en = 0b0100`), default (identity) pin crossbars after reset |
| CEC line | **`uio[0]`** = lane 2 logical pin 0 |
| Drive | open drain: `uio_out[0]` is always 0; `uio_oe[0] = 1` pulls the line low, `uio_oe[0] = 0` releases it |
| Sense | `uio_in[0]` = the line level (wired-AND of Plumb and every other device; the pull-up is external) |
| Other pins | `uio_oe[3:1]` stay 0 (not driven); lanes 0, 1, 3 unused |

A far-end model connects as: `line = 0 if (uio_oe[0] or any follower/other initiator pulls low) else 1`,
and feeds `line` back on `uio_in[0]` every cycle.

## Loading and starting

1. Reset (`rst_n = 0`), then in config mode (`ui_in[7] = 1`) write the 64 assembled words into lane 2
   IMEM at addresses 0..63 (loader command `0x1`).
2. If a message is longer than 4 blocks, enable live streaming (command `0x8`, `w[0] = 1`) so bytes
   can be pushed while the lane runs.
3. Push the message bytes into lane 2's HOST_RX FIFO (command `0x5`, lane 2) and enable lane 2
   (command `0x2`, mask `0b0100`). Then `ui_in[7] = 0`.

## How the host supplies a message

- A message is 1 to 16 bytes, one byte per CEC block, in order: **byte 0 = header block**
  (`initiator << 4 | destination`), then opcode and operands. There is **no length byte**.
- The program takes byte 0 as soon as the FIFO has it. It takes byte k (k >= 1) right after the
  8th data bit of block k-1 has ended. **If the FIFO is empty at that moment, block k-1 is the last
  block: its EOM bit is 1.** Otherwise EOM = 0 and the byte just taken is block k.
- The FIFO holds 4 bytes. Messages of up to 4 blocks can be queued in full before starting.
  Longer messages must be streamed (live streaming mode), keeping at least one byte queued:
  byte k is taken at about `S + 227,355 + (10k - 2) * 119,825` cycles, where `S` is the cycle of the
  start bit's falling edge. Byte k may be pushed any time after byte k-4 has been taken.
- **One message at a time.** Do not queue the next message's header until the status (below) of
  the current one is final, or it is taken as another block of the current message.
- If the message fails (status 0x01, 0x03, 0x09, 0x32), the program discards the bytes still in
  the FIFO at that moment. Do not push more bytes of a failed message.
- Broadcast is recognised by destination 15 (`header & 0x0F == 0xF`); it changes how the ACK bit is
  read (below).

## Wire timing (cycles from the falling edge of each bit)

| Item | Plumb | CEC spec (nominal, min..max) |
| --- | --- | --- |
| Signal free time before the start bit: the line must have been high continuously for | 844,800 .. ~862,000 (16.9 .. 17.2 ms), counted after byte 0 is taken; restarts whenever the line is seen low (sampled every 66 cycles) | >= 7 bit periods (16.8 ms) for a new frame by the same initiator; 5 / 3 bit periods in other cases |
| Start bit low | 182,541 (3.651 ms) | 3.7 ms (3.5..3.9) |
| Start bit period (start fall to first data fall) | 227,355 (4.547 ms) | 4.5 ms (4.3..4.7) |
| Logical 1: low | 29,953 (0.599 ms) | 0.6 ms (0.4..0.8) |
| Logical 0: low | 75,013 (1.500 ms) | 1.5 ms (1.3..1.7) |
| Data bit period (fall to next fall) | 119,820 .. 119,827 (2.396 ms) | 2.4 ms (2.05..2.75) |
| Plumb's sample point (ACK and read-back) | 52,482 (1.050 ms) | 1.05 ms (0.85..1.25) |

Bits sent: 8 data bits MSB first, EOM (1 = last block), then the ACK bit, which Plumb sends as a
logical 1 (low 29,953 cycles) and samples at 52,482 cycles.

- Directly addressed message (destination 0..14): ACK bit read **0** = acknowledged. A follower
  acknowledges by holding the line low across the sample point (spec: until 1.5 ms).
- Broadcast (destination 15): ACK bit read **1** = accepted; read 0 = a follower rejected it.
- Arbitration / read-back: every bit Plumb sends as 1 (data, EOM) must read 1 at the sample point.
  If it reads 0 (another initiator drives a 0), Plumb stops (it is already releasing the line).
- Plumb stops after the first failing bit: it finishes that bit cell with the line released and
  sends nothing more. After the last ACK, or a failure, the line stays released.

## What the program reports (HOST_TX, read with readback lane 2)

Read with loader command `0x7` (`readback_lane = 2`); the byte appears on `uo_out[7:0]` while
`ui_in[7] = 1`. (Config mode pauses the lanes for the length of the command; a few dozen cycles do
not matter at CEC timescales.)

| Status | Meaning |
| --- | --- |
| `0x00` | sending: written when byte 0 (header) is taken; also the value after reset |
| `0x04` | done: every block was acknowledged (directly addressed) / not rejected (broadcast) |
| `0x01` | a data bit sent as 1 read back 0: lost arbitration (in the header) or bus error; stopped after that bit |
| `0x03` | NACK on a block that was not the last (ACK bit read 1 directed, 0 broadcast); stopped after that ACK |
| `0x09` | NACK on the last block |
| `0x32` | the EOM bit (1) of the last block read back 0 |

The status is written after the last bit cell of the message (about 119,820 cycles after its
falling edge). Retries are up to the host: push the message again; the program waits the signal
free time (>= 7 bit periods, which also covers the 3-period retry minimum) before the start bit.
