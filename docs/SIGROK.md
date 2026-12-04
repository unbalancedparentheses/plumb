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
2. **USB low speed: the chip's handshake does not decode.** In `test_13` sigrok decodes the
   host's SETUP data packet and the chip's DATA1 keyboard report (CRC16 valid), but the chip's
   handshake after the SETUP data reports "SYNC ERROR: 00000101 / shorter than 16 bits". The
   chip's first driven stretch there is 274 cycles, 8.3 bit times, so the packet starts off the
   bit grid. To investigate before enumerating on a real PC.
3. **WS2812B: test timing is not the datasheet's.** The firmware sends 16 cycles per bit (320 ns
   at 50 MHz) with 5- and 11-cycle high times; WS2812B wants about 1.25 us per bit with
   0.4/0.8 us high times, and 24 bits per LED. sigrok sees 7 of the 8 bits (the test ends
   without the reset gap). Real LEDs would not light correctly at these timings.
4. **1-Wire: cycle-scaled timing.** The test uses a reset pulse of at least 30 cycles; the
   standard wants 480 us (24,000 cycles at 50 MHz) and 60 us slots. sigrok reports "Low signal not
   long enough" throughout. A real DS18B20 would not answer.
5. **I2C** passes the decoder, but SCL toggles about every 5–10 cycles, a 2.5–5 MHz bus. Real I2C
   devices allow 100 kHz, 400 kHz or 1 MHz, so the hardware demo needs a slower SCL.
