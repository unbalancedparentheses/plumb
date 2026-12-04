# Outside decoders: sigrok reads Plumb's pins

Every RTL test can record its pins (`PLUMB_CAPTURE_DIR`, see `test/pin_capture.py`), one
sample per chip clock at 50 MHz. `scripts/sigrok_check.py` hands each capture to
[sigrok](https://sigrok.org)'s protocol decoders, decoders we did not write, and checks that they
report what the test expects. Each check also inverts one bit of the waveform; the expected
decode must then fail, so a check cannot pass by decoding nothing. Run it with
`make sigrok-check` (sigrok-cli 0.8.0, libsigrokdecode 0.5.3 from nixpkgs).

Only the stretches where the lanes run are decoded. While a non-streaming host command is in
progress the lanes pause and `uo_out` shows the readback byte (`docs/ISA.md`); a peer on those
pins would see that byte, so sessions with a live peer should use streaming mode.

## Results (December 4, 2026, branch `fw/real-world-timing`)

| Check | Capture | sigrok decoder | Result | Note |
|---|---|---|---|---|
| UART TX, uo0 | `test_01_uart_tx_and_crossbar` | `uart` | PASS | 8 cycles/bit at 50 MHz = 6.25 Mbaud |
| UART TX, crossbar copy on uo5 | `test_01_uart_tx_and_crossbar` | `uart` | PASS |  |
| SPI mode 0 master, MOSI | `test_03_spi_master_full_duplex` | `spi` | PASS |  |
| SPI mode 0 master, MISO | `test_03_spi_master_full_duplex` | `spi` | PASS |  |
| I2C master, 100 kHz (open drain, slave modelled) | `test_04_i2c_open_drain_master` | `i2c` | PASS | SCL period 500 cycles = 10 us (100 kHz) |
| I2C master, 400 kHz (open drain, slave modelled) | `test_04b_i2c_fast_mode_400khz` | `i2c` | PASS | rate words patched: SCL period 125 cycles = 2.5 us (400 kHz) |
| CAN 2.0A transmitter (wired-AND bus, receiver modelled) | `test_17_can20_open_drain_frame` | `can` | PASS | 100 cycles/bit at 50 MHz = 500 kbit/s; frame 1 ACKed by the receiver, frame 2 not |
| SWD host: DPIDR read | `test_19_swd_host_reads_rp2040_dpidr` | `swd` | PASS |  |
| USB low speed: DATA0 -> ACK, IN -> 8-byte HID report | `test_13_usb_ls_8byte_hid_keyboard_report` | `usb_signalling` | PASS | every packet, the chip's ACK and DATA1 included, with no SYNC, PID or CRC error |
| USB low speed: enumeration (SETUP, DATA0 -> ACK, IN -> DATA1 twice) | `test_08_usb_ls_bidirectional_hid_enumeration` | `usb_signalling` | PASS |  |
| WS2812B, two LEDs then one | `test_10_ws2812b_neopixel` | `rgb_led_ws281x` | PASS | 62 cycles/bit = 1.24 us, T0H 0.4 us, T1H 0.8 us, 24-bit GRB, reset 301 us |
| 1-Wire master (open drain, slave modelled) | `test_11_onewire_single_pin_master` | `onewire_link` | PASS | standard speed: reset 500 us, 70 us slots, write-1 low 6 us, write-0 low 64 us |

All 12 checks pass, each with its negative control failing as it should.

## What the failures meant

Each one was a real limit of the firmware or the test, found by the outside decoder. None was
a chip (RTL) problem; `src/` is unchanged, and all five are fixed in firmware and tests (item 2
by the USB handshake fix, items 1, 3, 4 and 5 by the real-world timing change). The findings are
kept below with what changed.

1. **CAN: the frame's tail was wrong on the wire. Fixed.** `can_20_tx` streamed whole bytes, so
   the test padded the 42-bit frame with `1,0,1,0,1,0`, sent after the CRC: the ACK slot was
   driven dominant and a dominant bit sat inside the end of frame ("End of frame (EOF) must be 7
   recessive bits"), and 20 cycles/bit was 2.5 Mbit/s. Now the host sends the length in bits of
   SOF..CRC first, stuffing stops after the CRC, and the firmware itself sends the CRC delimiter,
   a recessive ACK slot, the ACK delimiter and 7 recessive EOF bits, at 500 kbit/s (100 cycles per
   bit: the most common CAN rate, supported by every transceiver and longer buses, and slow
   enough for the host to stream the frame). The test wires the chip to an independent receiver
   (wired-AND bus) that ACKs; sigrok reads `ACK slot: ACK` for that frame and `ACK slot: NACK` for
   a second frame sent with the receiver offline, and the firmware reads the same back.
2. **USB low speed: the chip drove SE0 before its first packet. Fixed.** In `test_13` sigrok
   decoded the host's DATA0 and the chip's DATA1 report but reported "SYNC ERROR: 00000101" and
   "Invalid packet (shorter than 16 bits)" for the chip's ACK. Pin by pin (raw `uio_out`/`uio_oe`,
   so not a capture artifact; the host model only drives J there, so not a test-model artifact):
   the host's EOP ends (SE0 to J) at cycle 3254 of the segment; at 3332 the chip enables its
   drivers and drives **SE0 for 10 cycles**, then from 3342 a correct packet on the 33-cycle grid:
   SYNC `K J K J K J K K`, then `J J K J J K K K`, which NRZI-decodes LSB first to `0xD2` (ACK),
   then 2 bit times of SE0, 1 bit time of J, and release. The SOP is 88 cycles (2.67 bit times)
   after the host's EOP, inside USB 2.0's 2 to 6.5 bit times (§7.1.18.1). So SYNC, PID, bit widths
   and turnaround were right; the fault was the SE0 in front. (The earlier "274 cycles, 8.3 bit
   times" was a mismeasurement; the driven stretch is 637 cycles: 10 of SE0, 19 bit times.)

   Root cause, in firmware: a lane's output latch resets to `00`, which on D+/D- is SE0.
   `usb_ls_hid8_tx.pasm` enabled the drivers (`SETOE 0x3, 0x3`) and spent 10 cycles setting up
   before its first `SETPIN`, so the latch's SE0 went onto the bus. Later packets were clean only
   because the previous EOP had left the latch at J. USB requires the bus to go from idle J
   straight to the SYNC's first K; an SE0 there is a false end of packet. sigrok's
   `usb_signalling` starts a packet only on a J-to-K transition, so it missed the first K and
   locked on the second, reading the SYNC two bits late. `usb_ls_tx.pasm` (`test_08`) had the
   same fault for 2 cycles (sigrok gives the same SYNC error on that ACK); no check decoded
   `test_08` before. The cocotb decoder skipped to the first K and never saw it.

   Fix (firmware and tests; `src/` unchanged): `usb_ls_tx.pasm` sets the latch to J
   (`SETPIN 0x2, 0x3`) before `SETOE` (63 of 64 words). `usb_ls_hid8_tx.pasm` already used all 64
   words, so its EOP tail moved to the start of the program: the program now begins with
   `SETPIN J; NOP 31; SETOE 0; EVTOUT 4`, which at start-up presets the latch to J (the
   `EVTOUT 4` pulse comes while Lane 2 is not waiting for it, so it is ignored), and after a
   packet the EOP's SE0 is followed by `JMP` to it as the EOP's J bit (SE0 still 66 cycles, J 33).
   The chip now drives J until the SYNC. Turnarounds are 88 (test_13) and 81 cycles (test_08 ACK),
   2.67 and 2.45 bit times. The cocotb decoder (`usb_device_response` / `usb_decode_ls_packet`
   in `test/test_plumb.py`) now records the whole driven stretch of every chip packet in
   `test_08` and `test_13` and requires: only J before the SYNC, D+ and D- driven together, every
   transition on the 33-cycle grid, SYNC `KJKJKJKK`, a valid PID, EOP of exactly 2 bit times of
   SE0 then 1 of J before release, and the SOP 2 to 6.5 bit times after the host's EOP. With the
   old firmware it fails both tests. `scripts/sigrok_check.py` now decodes `test_13` and `test_08`
   and requires every packet in order (host SETUP/DATA0/IN, chip ACK and DATA1 with their bytes)
   with no SYNC, PID, CRC, bit-stuffing, EOP, keep-alive or reset annotation; on the old firmware
   both checks fail. The negative control inverts D+ and D- together for one whole bit cell (a J
   and K swap): inverting only D+ turns J into SE1, which the decoder reads as a transition just
   like the original one, so that control could still decode.

   `usb_ls_hid.pasm` (`test_05`) is a codec and bit-stuffing demo at a few cycles per bit, not
   USB wire timing, and is not decoded by sigrok; it also enables its drivers one cycle before
   setting J.

3. **WS2812B: test timing was not the datasheet's. Fixed.** It was 16 cycles per bit (320 ns)
   with 5- and 11-cycle highs, 8 bits, and no reset gap. Now 62 cycles per bit (1.24 µs), high
   0.40 / 0.80 µs, low 0.84 / 0.44 µs (all within ±150 ns), 24-bit GRB words for any number of
   LEDs, and a 301 µs low after each frame (more than the 280 µs of current WS2812B parts, which
   also covers the 50 µs of older ones). sigrok decodes both LEDs of the first frame, the reset,
   and the one LED of the second frame.
4. **1-Wire: cycle-scaled timing. Fixed.** The reset was 30 cycles; now standard speed: reset
   500 µs, DQ released 482 µs with presence sampled at 70 µs, 70 µs slots, write-1 low 6 µs,
   write-0 low 64 µs, read sampled at 13 µs. sigrok's link and network decoders read reset,
   presence, `ROM command: 0xcc 'Skip ROM'` and the data byte `0x5b` from the slave. A first run
   released DQ for exactly 480 µs and sigrok's decoder (which times recovery from the end of its
   480 µs presence window) flagged the first slot's recovery as too short; the release is now 2 µs
   longer.
5. **I2C: SCL was 2.5–5 MHz. Fixed.** Now 100 kHz by default, meeting every standard-mode
   minimum (tLOW 5.1 µs, tHIGH 4.9 µs); the rate is two words of the program and the tests also
   run it at 400 kHz. sigrok decodes an ACKed and a NACKed address at 100 kHz and two ACKed
   writes at 400 kHz.
