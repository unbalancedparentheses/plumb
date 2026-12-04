# LPC host on Plumb: interface

Plumb is the LPC **host**: it drives LCLK, LFRAME# and LAD[3:0], runs target I/O and memory
read and write cycles (Intel LPC Interface Specification 1.1, sections 4.2 and 5), handles
SYNC (ready, short wait, long wait, error) and both turn-arounds, and aborts a cycle that gets
no SYNC. DMA, bus master and firmware memory cycles are not implemented.

## Programs and lanes

The host needs 6 signals (LCLK, LFRAME#, 4 bidirectional LAD lines) and a lane has 4 outputs,
so two lanes run together, synchronised by inter-lane events:

| Lane | Program | Role |
| --- | --- | --- |
| 2 | `firmware/programs/blind_lpc.pasm` | drives LAD[3:0]; sequences START, CYCTYPE+DIR, ADDR, write DATA, host TAR; takes host bytes; publishes the status |
| 3 | `firmware/programs/blind_lpc_clk.pasm` | drives LCLK, LFRAME#, LRESET#; reads LAD; runs SYNC, read DATA, target TAR, abort; publishes read data |

Lanes 0 and 1 are unused (disabled).

## Pin map

The output crossbar stays at its reset identity. The input crossbar must be changed for lane 3.

| Pad | Signal | Direction (from Plumb) | Driven by |
| --- | --- | --- | --- |
| `uio[0]` | LAD0 | in/out | lane 2 pin 0 (`uio_oe[0]`) |
| `uio[1]` | LAD1 | in/out | lane 2 pin 1 |
| `uio[2]` | LAD2 | in/out | lane 2 pin 2 |
| `uio[3]` | LAD3 | in/out | lane 2 pin 3 |
| `uio[4]` | LCLK | out | lane 3 pin 0 |
| `uio[5]` | LFRAME# | out | lane 3 pin 1 |
| `uio[6]` | LRESET# | out, held high (never asserted) | lane 3 pin 2 |
| `uio[7]` | not used | not driven (`uio_oe[7] = 0`) | |

LAD is read back on `uio_in[3:0]`. `uo_out`, `ui_in[4:0]` are not used. `ui_in[7:5]` is the
host SPI port (`cfg_mode`, `cfg_sclk`, `cfg_mosi`), as in `docs/ISA.md` section 5.

Pull resistors on the board (required, see "cfg mode" below): LAD[3:0] pull-ups (the LPC spec
requires them, 15k to 100k), LFRAME# pull-up, LRESET# pull-up, **LCLK pull-down**. In a
simulation, a pad whose `uio_oe` bit is 0 and that the far end does not drive takes its pull
level.

## Loading and starting (host SPI commands, `docs/ISA.md` section 5)

1. Reset (`rst_n` low for 2+ cycles).
2. In cfg mode: write `blind_lpc.pasm` to lane 2 and `blind_lpc_clk.pasm` to lane 3 (command
   `0x1`, one word per instruction, assembled with `firmware/plumb_asm.py`).
3. Input crossbar, command `0x4`, four times: `log_in = 12+k`, `phys_src = 8+k` for k = 0..3
   (`make_in_xbar_cmd(12 + k, 8 + k)` in `firmware/rp2350_loader.py`): lane 3 inputs 0..3 read
   `uio_in[0..3]` = LAD0..LAD3.
4. Lane enable, command `0x2`, mask `0b1100` (lanes 2 and 3 together, so they start on the
   same cycle).
5. Drop `cfg_mode`. After a few cycles the bus idles: LCLK low, LFRAME# high, LRESET# high,
   LAD driven to `1111`.

## Commands: bytes pushed to lane 2's host RX FIFO

Command `0x5` with `lane = 2`, one byte each. Push one LPC cycle as:

| Byte | Content |
| --- | --- |
| 1 | `C` = CYCTYPE+DIR in the high nibble, low nibble 0: `0x00` I/O read, `0x20` I/O write, `0x40` memory read, `0x60` memory write. Other values are not supported. |
| 2.. | address, most significant byte first: 2 bytes (I/O, 16-bit) or 4 bytes (memory, 32-bit) |
| last | writes only: the data byte |

So an I/O read is 3 bytes, an I/O write 4, a memory read 5, a memory write 6.

The FIFO holds 4 bytes; a push to a full FIFO is lost. Lane 2 pops `C` as soon as it sees it
and starts the cycle (START clock), then pops each address byte when its first nibble is
due, and the data byte after the address. **If the next byte is not there yet, LCLK simply
stops (low) until it arrives**, then the cycle continues; nothing else changes on the wire.
So: push up to 4 bytes, and push the rest only after the lane has popped some (for example
200 chip cycles after starting the lanes from cfg mode, or with live streaming, command
`0x8`, as the FIFO drains). Push the next cycle's bytes only after the current cycle's status
is not 0x00 (see below), or queue them if the FIFO has room.

## What the program reports

Read with command `0x7` (select readback lane) while `cfg_mode = 1`; the byte is on
`uo_out[7:0]`.

Lane 2 (status):

| Value | Meaning |
| --- | --- |
| `0x00` | cycle in progress (written when the START clock is requested) |
| `0x08` | finished, SYNC was `0000` (ready) |
| `0x0A` | finished, SYNC was `1010` (error); for a read the data byte was still transferred |
| `0x0C` | aborted: no SYNC (or a reserved SYNC value) on 3 clocks of the SYNC phase |

Lane 3 (data): after a read that finished with `0x08` or `0x0A`, the data byte read; after
an abort, the LAD nibble that caused it (`0x0F` when nobody answered). Lane 3 writes it
before lane 2 writes the status, so it is valid once the status is not `0x00`.

Lane 2 writes `0x00` in the cycle it pops `C` (a few cycles after the lanes run with `C` in
the FIFO), so poll only after that, e.g. 50 cycles after leaving cfg mode with `C` pushed.
After the status, lane 2 waits 16 cycles on its own before it takes the next `C`, so the host
needs no extra wait. Bytes of the next cycle may already be queued, but then its `0x00` and
results overwrite the earlier ones, so read them first.

## cfg mode while running: a rule for the host

In cfg mode the chip forces all `uio_oe` to 0 (`docs/ISA.md` / `chipOutputs`), so every LPC
pad floats to its pull: LCLK low, LFRAME# high, LAD 1111. The lanes pause and keep their
state. To keep LCLK clean, **enter cfg mode only while LCLK is low** (it is high for exactly
one chip cycle per clock, so a host that watches `uio[4]`, or the testbench, can always do
this). Then a cfg-mode pause is just a stopped clock; no LCLK edge happens during it.

## Wire timing (chip cycles of 20 ns at 50 MHz)

LCLK is **not free-running**. Each LPC clock is one LCLK pulse: **high for exactly 1 cycle
(20 ns)**, then low until the next clock. LCLK rests low between cycles and whenever the host
is waiting for bytes (PCI, whose clock LCLK is, allows any frequency from DC to 33 MHz and a
clock stopped low). Rise to rise is at least 6 cycles (8.3 MHz), 15 cycles (3.3 MHz) while
the host drives nibbles, and longer at byte boundaries and while the target inserts waits.

- Sample host outputs (LAD, LFRAME#) on the LCLK rising edge: the chip cycle in which
  `uio_out[4]` becomes 1 (with `uio_oe[4] = 1`). They are stable for at least 2 cycles before
  that cycle and during it. LAD changes only while LCLK is low; LFRAME# returns high in the
  same cycle in which LCLK falls (1 cycle = 20 ns of hold after the rising edge).
- LAD from the target: Plumb samples it while LCLK is low, before the next rising edge.
  A target that reacts to a rising edge must have its next nibble on `uio_in[3:0]` **at most
  5 chip cycles after the cycle in which it saw LCLK rise** (the implementer's test passes
  with the new value first present 1 to 6 cycles after the rise cycle, and fails at 7). In the simplest
  model, change LAD in the cycle right after the rising edge.
- LFRAME# goes low for the START clock only (one clock), and for 4 clocks on an abort.

## Cycle formats on the wire (one entry per LCLK rising edge)

Host-driven clocks have `uio_oe[3:0] = 1111`; target clocks have `uio_oe[3:0] = 0000`.

- I/O write: START `0000` (LFRAME# low), CYCTYPE `0010`, ADDR 4 nibbles MSN first, DATA
  2 nibbles LSN first, TAR `1111` (driven), TAR (released, pull-ups), then SYNC from the target
  (any number of `0101`/`0110` then `0000` or `1010`), then 2 TAR clocks (target).
- I/O read: START, CYCTYPE `0000`, ADDR 4, TAR 2, SYNC n, DATA 2 (LSN first, from the
  target), TAR 2 (target).
- Memory: CYCTYPE `0100` (read) / `0110` (write), ADDR 8 nibbles, otherwise the same.
- After the target's 2 TAR clocks Plumb drives LAD = `1111` again (before the next clock).
  The next START may follow immediately.
- SYNC policy: `0000` ready, `1010` error (cycle completes, data still read), `0101` and
  `0110` wait with no limit; any other value, including `1111` (no one driving), counts, and
  the third such clock in the SYNC phase triggers an abort.
- Abort (spec 4.2.1.13): the 3rd undefined SYNC clock is followed by 4 clocks with LFRAME#
  low; LAD is released on the first 3 and driven `1111` by Plumb on the 4th; then one clock
  with LFRAME# high and LAD `1111`. Status `0x0C`.

## Not covered

DMA, bus master, firmware memory (START `1101`/`1110`) cycles, LDRQ#, SERIRQ, CLKRUN#,
LPCPD#. LRESET# is held high and never asserted. LCLK is far below 33 MHz (see above).
