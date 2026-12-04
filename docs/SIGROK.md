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

## Results (December 4, 2026, `main` at c5c008a)



## What the failures mean

Each one is a real limit of the firmware or the test as shipped, found by the outside decoder.
None is a chip (RTL) problem; all are fixed in firmware or tests.

1. **CAN: the frame's tail is wrong on the wire.** `can_20_tx` streams whole bytes, so the test
   pads the 42-bit frame with `1,0,1,0,1,0` and those bits are sent after the CRC. The
   transmitter therefore drives the ACK slot dominant and puts a dominant bit inside the end of
   frame; sigrok reports "End of frame (EOF) must be 7 recessive bits". A real CAN receiver would
   flag a form error and reject the frame. Fix: give the firmware the frame length in bits so it
   stops after the CRC and sends CRC delimiter, a recessive ACK slot, ACK delimiter and 7
   recessive EOF bits itself. Also: 20 cycles/bit is 2.5 Mbit/s at 50 MHz, above CAN 2.0's
   1 Mbit/s; the demo should run at 500 kbit/s or 1 Mbit/s (100 or 50 cycles/bit).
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

3. **WS2812B: test timing is not the datasheet's.** The firmware sends 16 cycles per bit (320 ns
   at 50 MHz) with 5- and 11-cycle high times; WS2812B wants about 1.25 us per bit with
   0.4/0.8 us high times, and 24 bits per LED. sigrok sees 7 of the 8 bits (the test ends
   without the reset gap). Real LEDs would not light correctly at these timings.
4. **1-Wire: cycle-scaled timing.** The test uses a reset pulse of at least 30 cycles; the
   standard wants 480 us (24,000 cycles at 50 MHz) and 60 us slots. sigrok reports "Low signal not
   long enough" throughout. A real DS18B20 would not answer.
5. **I2C** passes the decoder, but SCL toggles about every 5–10 cycles, a 2.5–5 MHz bus. Real I2C
   devices allow 100 kHz, 400 kHz or 1 MHz, so the hardware demo needs a slower SCL.
