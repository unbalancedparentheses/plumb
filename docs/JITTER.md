# Receive margin under jitter

How much frequency error and edge jitter each Plumb receiver tolerates, measured on the RTL in
lockstep with the Lean model, and how that compares with the protocol specs and, for UART, with
the range the verified timing checker proves.

- Generated tables (every grid point): [`jitter/results.md`](./jitter/results.md)
- Plots: [`jitter/uart_rx.svg`](./jitter/uart_rx.svg), [`jitter/man_rx.svg`](./jitter/man_rx.svg),
  [`jitter/eth_rx.svg`](./jitter/eth_rx.svg), [`jitter/usb_rx.svg`](./jitter/usb_rx.svg)
- Reproduce: `nix develop -c make jitter-sweep` (about an hour, outside `make all`; writes
  `build/jitter/*.json`, then `docs/jitter/`). `make test` runs a fast subset (15 points, about
  ten seconds) that asserts the results below still hold.

## Summary

| Receiver | Zero-error frequency range, no jitter | ... with jitter | Spec | Verdict |
| --- | --- | --- | --- | --- |
| UART RX, 8 cycles/bit | −5.5 % .. +4.0 % (grid); the proved corners −5.882 % and +4.348 % pass 1,000 frames, 0.25 % beyond them fail ~10 % | ±1 cycle (0.125 UI): −3.5 % .. +1.5 %; ±2 cycles: 0 % only | ±2–3 % typical | Meets ±3 % with clean edges, and ±2 % with up to ±0.5 cycle (10 ns) of jitter. Contains the proved range, which is tight. |
| Manchester RX (`manchester_rx`), 16 cycles/bit | −2.0 % .. +3.0 % | ±1 cycle: −1.0 % .. +1.5 %; ±2 cycles: 0 % only | none (Plumb's own format); 802.3 scaled to the bit: ±0.01 %, ±0.135 UI = ±2.2 cycles | **Fixed:** lost back-to-back frames (102 of 1,000 right). Now error-free back to back; below the scaled 802.3 jitter tolerance. |
| Ethernet RX (`eth_10baset_rx_bridge`), 50 cycles/bit | −0.5 % .. +0.5 % (1,000 frames at 0 %) | ±2.5 cycles (0.05 UI): ±0.3 %; ±5 cycles: ±0.1 %; ±6.75 cycles: none (8.9 % frame errors at 0 %) | 802.3 14.3.1.3.1 scaled: ±0.01 %, ±13.5 ns per 100 ns bit = ±6.75 cycles | Frequency: ±0.01 % is far inside. Jitter: **fails** the scaled 802.3 tolerance (9–12 % of frames at ±0.01 %, ±6.75 cycles). Absolute 13.5 ns (0.7 cycle) is fine, but this program runs at 1 Mbit/s, not 10. Cannot receive a full-length frame at 802.3 clock tolerance (finding 4). |
| USB low-speed RX (`usb_ls_rx`), host to device | −3.0 % .. +3.0 % (1,000 frames at −1.5, 0, +1.5 %) | ±4 cycles (0.12 UI): −2.0 % .. +1.5 %; ±6 cycles: ±1.0 % | ±1.5 % (USB 2.0 7.1.11); receiver jitter tolerance tUJR1 ±152 ns between consecutive transitions (Table 7-10), ±3.8 cycles per edge | **Fixed (twice):** packets at the minimum gap were misread, and a host 1.5 % slow at tUJR1 jitter lost 4.8 %. Now 1,000 of 1,000 at −1.5, −1, 0, +1, +1.5 % with ±3.8 cycles. |

Findings, in order of importance:

1. **`usb_ls_rx` misread host packets sent at the minimum inter-packet gap** (fixed, separate
   commit). USB 2.0 7.1.18.1 allows 2 bit times from the SE0-to-J edge of one EOP to the SYNC of
   the next packet. The receiver waited `WAITPIN_HI 1, 70` after every EOP (the delay a device
   needs before it answers) and was back at its head only 78 cycles (2.3 bit times) after the
   J, so the next packet's first SYNC edge was missed and it synchronised on a later edge: at
   0 % error and no jitter, 3 of 1,000 packets were read right. The fix moves the wait into the
   two paths that answer (`NOP 69` before their `EVTOUT`, which fires on the same cycle as
   before, so `test_08` and `test_13` still see the same turnaround); a PID that needs no answer
   re-arms 9 cycles after the J. With 3 bit times the old receiver was error-free (1,000 of
   1,000), so the old tests, which leave 3, did not see it.
2. **`manchester_rx` lost frames sent back to back by `manchester_tx`** (fixed, separate commit).
   The transmitter starts the next start-of-frame pulse 156 cycles after the previous one; the
   receiver waited out bit 7's 15-cycle sample delay and then `WAITPIN_LO 0, 4`, and was armed
   again only after 168 cycles. Every frame after the first was lost or read misaligned (102 of
   1,000 right). The fix is the one `uart_rx` already had: sample bit 7 outside the loop with no
   trailing delay and go straight back to the head (a steady high after a 1 is not a rising
   edge, so the `WAITPIN_LO` is not needed). Re-armed after 148 cycles; the sample cycles are
   unchanged.
3. **`usb_ls_rx` sampled every bit about 4 cycles early** (fixed, separate commit). Its loop is
   33 cycles per bit, a 1.5 Mbit/s host's bit is 33.33, and the wait from the SOP edge to the
   first sample (`SYNC_K_WAIT 247`) centred the samples for a host 1 % fast. With clean edges
   that still covered ±1.5 %, but with the receiver jitter USB requires a receiver to accept
   (tUJR1, ±152 ns between transitions, ±3.8 cycles per edge) a host 1.5 % slow lost 48 of
   1,000 packets. `SYNC_K_WAIT 251` puts the PID samples between 2 cycles late (bit 0) and on
   centre (bit 7) for a nominal host; now 0 of 1,000 at −1.5 %, −1 %, 0 %, +1 % and +1.5 %
   with that jitter. Only the sample cycles move; the answer is timed from the EOP.
4. **The Manchester receivers do not recover the clock.** Both synchronise once, on the first
   rising edge, and then sample at fixed intervals. Their tolerance is a window of ±4 cycles
   (`manchester_rx`, ±0.25 UI) or −12/+13 cycles (`eth_10baset_rx_bridge`) around one sample
   point, shared between the drift since the start of the frame and the jitter of both the sync
   edge and the sampled edge. Measured: `manchester_rx` tolerates ±2 cycles (0.125 UI) of jitter
   only at 0 %, `eth_10baset_rx_bridge` ±5 cycles (0.1 UI) only within ±0.1 %; scaled to the
   bit, 802.3 asks ±0.135 UI (13.5 ns of a 100 ns bit), and at that the Ethernet receiver loses
   9–12 % of frames. The frame length is a second limit: with no clock recovery the drift over a
   frame must stay inside the same window. The 6-byte test frame (48 bits) tolerates ±0.5 %; a
   maximum-length 802.3 frame with preamble (12,208 bits) would tolerate about ±20 ppm, while
   802.3 allows ±100 ppm per station (up to 200 ppm between two). **Proposed fix (not done):**
   re-synchronise on every mid-bit transition, which Manchester guarantees: per bit, peek the
   first half, then `WAITPIN_FALL` or `WAITPIN_RISE` for the mid-bit edge and sample a fixed
   delay after it. The receiver then tracks any frequency error, and an edge's jitter only
   moves its own bit. It changes both programs' schedules (the Ethernet one interleaves the CRC
   step with the 50-cycle bit) and needs a timeout for a missing edge, so it is a rewrite with
   its own tests rather than a small fix. At real 10BASE-T speed (5 cycles per bit at 50 MHz)
   firmware sampling cannot do this at all; the README already says 10BASE-T needs a hardware
   serializer.
5. **UART measured range contains the proved range, and the proof is tight.** See below.
6. **No receiver filters glitches.** Each bit is one sample, so a glitch of one cycle or more
   that lands on a sample cycle flips the bit, and on an idle UART or Manchester line a glitch
   is a false start edge. The glitch rows in [`jitter/results.md`](./jitter/results.md) show
   it. A majority of three samples per bit would cost two instructions per bit; not done here.

## Method

### Stimulus generator (`test/line_stim.py`)

A transmitter is a list of `(level, length in UI)` segments per frame. `render(frames, ui,
Impairment(...), rng, idle, gap_ui=...)` turns them into the level the chip sees on each cycle:

- **Frequency error** `freq_err` (fraction, `ppm()` and `pct()` convert): the transmitter's UI
  is `ui / (1 + freq_err)`; positive means a fast transmitter.
- **Random per-edge jitter**, uniform (`jitter_uniform`, peak, U(−a, +a) cycles) and/or Gaussian
  (`jitter_gauss`, sigma in cycles), independent for every edge.
- **Duty-cycle distortion** `dcd` (cycles): rising edges `dcd/2` late, falling edges `dcd/2`
  early.
- **Glitches** (`glitch_rate` per cycle, Poisson; `glitch_width` cycles; for USB a glitch swaps
  J and K).

Edge times are real numbers. Sub-cycle jitter is modelled by the 20 ns sample grid: an edge at
real time `t` is first seen on cycle `ceil(t)`, which is the model of the verified timing checker
("cycle `c` sees the level at time `c`", `lean/Plumb/Timing/RxSound.lean`). Frames with a
fractional UI therefore start at every phase of the clock. If jitter moves an edge past the
previous one, the pulse between them vanishes. `python3 test/line_stim.py` runs its self check
(edge positions, DCD widths, jitter bounds and sigma, glitch counts, USB SYNC/EOP).

### Sweep (`test/test_jitter.py`)

For each receiver and each grid point, N frames with random payloads are sent back to back with
the minimum legal gap, through one cocotb `LockstepHarness`: every cycle compares
`(uo_out, uio_out, uio_oe)` with the compiled Lean model (`plumb-golden`), and the sweep refuses
to run without it. Between grid points the lanes are soft-reset (`0x6`, program memory kept).

- **Observation.** The receiver's `EVTOUT` wakes a four-instruction observer on lane 1 that
  pulses `uo_out[4]` low for one cycle; the harness then spends one cycle in `cfg_mode` reading
  the receiver's `HOST_TX` (readback lane selected once). The lanes are halted on that cycle and
  the stimulus is not advanced, so the receiver sees an unbroken line. Each frame owns the
  publications in a window after its start. A frame is right if it owns exactly one, with its
  byte. `usb_ls_rx` has no event for most PIDs, so its `HOST_TX` is read at the start of each
  packet's EOP; consecutive PIDs differ, so a lost packet shows as a stale value.
- **Counts.** Frames sent, right, lost (no publication), wrong; bit errors on the published byte
  of frames that arrived (lost frames are frame errors, not in the bit count).
- **N.** 1,000 frames at the points that matter (0 %, the spec corners, the proved corners),
  100 elsewhere (30 for Ethernet, whose frames are 2,500 cycles plus a soft reset). The
  zero-error boundary at a 100-frame point is a statistical statement: a point with 0 errors in
  100 frames can still fail at a rate below about 3 % (95 % confidence).
- **Grids.** Frequency error in 0.5 % steps (0.1 % for Ethernet) × peak uniform jitter of 0 to
  3/8 UI; then Gaussian jitter (sigma 1/32 to 3/16 UI), DCD (1/8 to 3/4 UI) and glitches at
  0 %; for USB, gaps of 3 and 4 bit times as well.
- **Seed** 2026 (`JITTER_SEED`); `JITTER_RX` picks receivers, `JITTER_N_KEY` / `JITTER_N_GRID`
  change N.

### Per receiver

| Receiver | Lane, pin | Frame | Gap | Published |
| --- | --- | --- | --- | --- |
| `uart_rx` | 0, `ui_in[0]` | 8N1, random byte | none (STOP then START) | `HOST_TX` + `EVTOUT 1` |
| `manchester_rx` | 0, `ui_in[0]` | SOF pulse (high 0.5 UI, low 0.75 UI), 8 Manchester bits LSB first, as `manchester_tx` sends it (last half-bit 3 cycles long) | 5 cycles low: `manchester_tx` back to back, measured on the Lean model | `HOST_TX` + `EVTOUT 2` |
| `eth_10baset_rx_bridge` | 0, `ui_in[0]` | 2 random bytes (bit 0 of byte 0 set: the program syncs on that rising edge) + CRC-32 FCS, Manchester at 50 cycles/bit | one frame per run (the program ends in a halt loop), soft reset between frames | CRC_OK on `uo_out[0]` and byte 1 in `HOST_TX` |
| `usb_ls_rx` | 2, `uio_in[1:0]` = {D−, D+} | SYNC, random PID, 11-bit token + CRC-5, NRZI, bit stuffing, EOP (2 UI SE0, 1 UI J) | 2 bit times of J (USB 2.0 7.1.18.1) | `HOST_TX` |

USB details: the PIDs are random bytes except DATA0 and IN (which make the firmware wake the
transmit lane; a four-instruction stand-in on lane 3 answers its event so a misdecode cannot
hang the sweep) and except bytes that would carry a stuff bit inside the PID (`usb_ls_rx` reads
the PID as 8 NRZI-decoded bits without unstuffing, which is right for all 16 valid PIDs, none of
which needs one). The firmware decodes only the PID, so that is what is measured; the token
body, its CRC-5 and data payloads are not received by this program.

The nominal UI is the receiver's for UART (8), Manchester (16) and Ethernet (50 cycles), and
the protocol's for USB (1.5 Mbit/s = 33.33 cycles; the firmware samples every 33, so its
centre is +1.0 %).

## Results

### UART RX

![UART RX margin](./jitter/uart_rx.svg)

With clean edges the zero-error range on the grid is −5.5 % .. +4.0 %; −6.0 % and +4.5 % fail
(4 % and 4 % of frames). The verified timing checker proves the shipped receiver correct, back to
back, for any transmitter period `P` in [23/3, 17/2] cycles per bit
(`firmware/timing/contracts.json`), that is a frequency error of −5.882 % .. +4.348 %.

- At exactly `P = 17/2` (−5.882 %) and `P = 23/3` (+4.348 %): **1,000 of 1,000 frames right**,
  no bit errors.
- 0.25 % beyond each corner (−6.132 %, +4.598 %): 110 and 96 frame errors in 1,000.

So the measured zero-error region contains the proved one, as it must, and the proved range is
tight to within 0.25 % on both sides: the checker's `uartRx_tight` result (bit 7 at +68 needs
`69/9 ≤ P ≤ 68/8`) is what the RTL does. No discrepancy.

Against the usual UART budget of ±2–3 % (total, both ends): ±3 % passes 1,000 frames with clean
edges and ±2 % with up to ±0.5 cycle (10 ns, 1/16 UI) of jitter. With ±1 cycle of jitter (20 ns,
1/8 UI) +2 % already loses 2 of 1,000 frames and +3 % 44: at 6.25 Mbit/s a 20 ns edge jitter is
large, and the sample point sits on average half a cycle late (an edge is seen on the cycle after
it happens), so the fast side gives out first. Gaussian jitter of σ = 0.5 cycle is error-free in
1,000 frames, σ = 0.75 gives 2 errors; DCD up to 4 cycles (half a UI of high-time loss) is
tolerated, 6 is not.

### Manchester RX (`manchester_rx`)

![Manchester RX margin](./jitter/man_rx.svg)

After the fix: −2.0 % .. +3.0 % with clean edges, back to back (1,000 frames at 0 % and at
±1 cycle). The receiver samples the second half-bit of each bit once, 32 + 16k cycles after the
start-of-frame edge; the half-bit is 8 cycles, so the timing budget is ±4 cycles (±0.25 UI) for
drift over 8.75 UI, quantisation and the jitter of both edges. With ±2 cycles of jitter only 0 %
is clean. There is no standard for this format; scaled to the bit, 802.3's ±0.135 UI is
±2.2 cycles, which this receiver does not meet.

Before the fix (firmware at commit `ca94185`, `JITTER_FAST_N=1000` on its fast subset, 1,000
frames each): back to back at 0 %, 102 right, 131 lost, 767 wrong; with 1.5 UI of idle between
frames, 1,000 right.

### Ethernet RX (`eth_10baset_rx_bridge`)

![Ethernet RX margin](./jitter/eth_rx.svg)

With clean edges: −0.5 % .. +0.5 % (1,000 frames at 0 %). The program synchronises on the
rising mid-bit edge of bit 0 and samples the second half of each bit 12 cycles after that edge
and every 50 cycles from then on: the second half spans 25 cycles, so the window is −12/+13
cycles, and 47 bits × 50 cycles × 0.5 % ≈ 12 cycles is where it runs out.

802.3 14.3.1.3.1 requires a 10BASE-T receiver to accept 13.5 ns of edge jitter (wide pulses 73 to
127 ns, narrow 23 to 77 ns, so the jitter is per edge) on a 100 ns bit, with transmitters at
10 Mb/s ± 0.01 %. (The clause text is quoted from the UNH-IOL MAU test suite, test 14.2.2; it was
not read in the standard itself.) This program runs at 1 Mbit/s, so the fair comparison is in
UI: ±0.135 UI = ±6.75 cycles. There it **fails**: 89 of 1,000 frames at 0 %, 115 and 95 at
±0.01 %. Bit errors (36 of 8,000 at 0 %) are lower than frame errors because only byte 1 is
published; the CRC check catches the errors in the other five bytes. In absolute terms 13.5 ns
is 0.7 cycle, which it tolerates at any 802.3 frequency error, but that compares a 1 Mbit/s
receiver with a 10 Mbit/s requirement.

Gaussian jitter of σ = 1.6 cycles is error-free in 100 frames, σ = 3.1 loses 8; DCD of
6.25 cycles (1/8 UI) is tolerated, 12.5 is not: the sync edge rises, so the sample point moves
DCD/2 late while a high second half ends DCD/2 early, and the 13-cycle late margin shrinks by the
whole DCD. See finding 4 for the frame-length limit and the proposed fix.

### USB low-speed RX (`usb_ls_rx`)

![USB LS RX margin](./jitter/usb_rx.svg)

After both fixes: −3.0 % .. +3.0 % with clean edges (before the centring fix: −2.0 % .. +3.5 %,
centred on +0.75 %). The receiver synchronises on the SOP edge (the first J-to-K of the SYNC),
samples SYNC bit 7 to seed the NRZI decoder and then the 8 PID bits every 33 cycles, with no
re-synchronisation; PID bit 7 is 15.5 bit times after the SOP, so a 1.5 % error is 7.75 cycles
of drift out of a 16.7-cycle half bit.

USB 2.0 requires ±1.5 % (low speed, 7.1.11) and, in Table 7-10, that a low-speed receiver accept
tUJR1 = ±152 ns of jitter between consecutive transitions (±200 ns over paired transitions).
Jitter between transitions is the difference of two edge errors, so with independent per-edge
jitter it corresponds to ±76 ns = ±3.8 cycles per edge. (These figures are from the USB 2.0
specification's Table 7-10; they were not re-checked against the text for this report.) At that jitter all five spec points pass 1,000 of 1,000: −1.5 %, −1 %, 0 %, +1 %,
+1.5 %. Before the centring fix, −1.5 % lost 48 of 1,000.

The conservative reading, ±152 ns on every edge independently (±7.6 cycles, so up to ±304 ns
between transitions), is not met: 3 of 1,000 lost at 0 %, 140 at −1.5 % and 194 at +1.5 %.
Meeting that would need re-synchronisation on NRZI transitions (a software DPLL: realign the
sample point a fixed delay after each transition), which costs instructions per bit that the
33-cycle loop has (it idles 29 of them); it is proposed, not done.

Packets at the minimum gap of 2 bit times are now received (1,000 of 1,000 at 0 %; 3 of 1,000
before the re-arm fix); gaps of 3 and 4 bit times are clean too. Gaussian jitter of σ = 2.1
cycles is clean in 300 packets, σ = 3.1 loses 1. Only the PID is measured: the program does not
receive the token body, its CRC-5 or data payloads.

### Other programs that sample an input

These are not swept: the chip generates the clock (SPI, I2C, SWD) or the time slot (1-Wire,
CAN ACK), so the far end has no free-running bit clock to be off in frequency. Their margin is a
fixed window in the firmware's cycle schedule (exact by `block_exact_timing`):

| Program | What is sampled | When | Requirement it meets |
| --- | --- | --- | --- |
| `spi_master` (mode 0, 5 cycles per bit, 10 MHz) | MISO | 1 cycle (20 ns) after SCLK rises | MISO valid ≤ 80 ns after SCLK falls, held ≥ 20 ns after it rises |
| `i2c_master` (100 kHz default) | SDA (ACK) | at the end of the ACK clock's high time | The slave has the whole SCL low (5.1 µs) and high (4.9 µs); I2C requires tVD;ACK ≤ 3.45 µs. No clock stretching. |
| `swd_host` (9 cycles per bit, 5.56 MHz) | SWDIO | 7 cycles (140 ns) after SWCLK rises, in the low phase, 2 cycles before the next rise | target output valid ≤ 140 ns after the rising edge |
| `can_20_tx` (100 cycles per bit) | ACK slot | cycle 50 of the slot (50 %) | an ACK edge may be ±50 cycles (±0.5 bit) off |
| `onewire_master` | presence; read slots | 70 µs after release; 13 µs after the slot starts | presence low for at least 60..120 µs (tPDH ≤ 60, tPDL ≥ 60); a slave holds a 0 ≥ 15 µs (tRDV); a 1 must rise through the pull-up within 7 µs of release (4.7 kΩ pull-up: roughly 1 nF of bus capacitance is the limit) |

## Reproducing and extending

```bash
nix develop -c make jitter-sweep                       # all receivers, then docs/jitter/
nix develop -c make jitter-sweep JITTER_RX=uart_rx     # one receiver
JITTER_N_KEY=10000 nix develop -c make jitter-sweep    # more frames at the key points
python3 test/line_stim.py                              # generator self check
```

A new receiver needs a frame builder (segments in UI), a setup (load the program, the observer
on a free lane), a point runner and a grid in `test/test_jitter.py`, and a spec entry in
`scripts/jitter_report.py`.
