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

## Results (December 4, 2026, branch `census/protocols`)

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
| USB low speed: DATA0 -> ACK, IN -> 8-byte HID report | `test_13_usb_ls_8byte_hid_keyboard_report` | `usb_signalling+usb_packet` | PASS | every packet, the chip's ACK and DATA1 included, with no SYNC, PID or CRC error |
| USB low speed: enumeration (SETUP, DATA0 -> ACK, IN -> DATA1 twice) | `test_08_usb_ls_bidirectional_hid_enumeration` | `usb_signalling+usb_packet` | PASS |  |
| WS2812B, two LEDs then one | `test_10_ws2812b_neopixel` | `rgb_led_ws281x` | PASS | 62 cycles/bit = 1.24 us, T0H 0.4 us, T1H 0.8 us, 24-bit GRB, reset 301 us |
| 1-Wire master (open drain, slave modelled) | `test_11_onewire_single_pin_master` | `onewire_link+onewire_network` | PASS | standard speed: reset 500 us, 70 us slots, write-1 low 6 us, write-0 low 64 us |
| DMX512 transmitter, two packets | `test_census_dmx512` | `uart+dmx512` | PASS | 250 kbit/s (200 cycles/bit), BREAK 176 us, MAB 16 us, BREAK to BREAK >= 1204 us |
| MIDI OUT, four channel messages | `test_census_midi` | `uart+midi` | PASS | 31,250 baud exactly (1600 cycles/bit) |
| LIN 2.x master, two frames | `test_census_lin` | `uart+lin` | PASS | 19,201 baud (2604 cycles/bit), break 13 Tbit, enhanced checksum computed by the firmware |
| Modbus RTU master, two frames | `test_census_modbus_rtu` | `uart+modbus` | PASS | 8E1 at 19,201 baud, CRC-16 computed by the firmware with the codec |
| Futaba S.BUS frame, 16 channels + failsafe | `test_census_sbus` | `uart+sbus_futaba` | PASS | inverted 8E2 at 100 kbaud exactly, parity computed by the firmware |
| AVR PDI: STCS x2, LDCS x2 with device replies | `test_census_avr_pdi` | `avr_pdi` | PASS | PDI_CLK ~1 MHz (50..62-cycle cells), parity computed by the firmware; device replies decoded too |
| T5577 downlink: standard write to block 1 | `test_census_t55xx` | `t55xx` | PASS | 125 kHz carrier (400 cycles), start gap 40 Tc, write gaps 24.5 Tc, 0/1 = 23.5/55.5 Tc of field |
| Microwire host, 93C46 x16: EWEN, WRITE, status poll, READ | `test_census_microwire` | `microwire+eeprom93xx` | PASS | SK 1 MHz (50 cycles, 500 ns high / 500 ns low) |
| MDIO clause 22 STA: write, two reads (PHY modelled) | `test_census_mdio` | `mdio` | PASS | MDC 2.5 MHz (20 cycles), 32-bit preamble, PHY drives read data 300 ns after MDC rises |
| NES console reads a standard controller (CD4021 modelled) | `test_census_nes_gamepad` | `spi+nes_gamepad` | PASS | LATCH 12 us, CLK 6 us low / 6 us high, 8 pulses |
| TLC5620 DAC: four register writes, then LDAC | `test_census_tlc5620` | `tlc5620` | PASS | CLK 1 MHz (50 cycles), LOAD and LDAC pulses 500 ns |
| ST7735 TFT: COLMOD, CASET, RASET, RAMWR 4 pixels, DISPON | `test_census_st7735` | `st7735` | PASS | SCL 12.5 MHz (4 cycles per bit), D/CX per byte |
| JTAG host: TAP reset, IR = IDCODE, 32-bit IDCODE read (TAP modelled) | `test_census_jtag` | `jtag` | PASS | TCK 5 MHz (10 cycles); IDCODE read 8 bits per DR scan, each scan Idle to Idle |
| 3-wire SPI mode 3 (one SDIO line): read ID, write 2 registers, 2-byte read | `test_census_spi3w` | `spi` | PASS | SCK 5 MHz (10 cycles); SDIO carries both directions, decoded as one data line |
| RC servo PWM, channel 0 (1.0 ms pulse, 50 Hz) | `test_census_servo_pwm` | `pwm` | PASS | frame 20.000 ms (1,000,000 cycles); width 1.000 ms + 4 us x v |
| RC servo PWM, channel 2 (2.0 ms pulse, 50 Hz) | `test_census_servo_pwm` | `pwm` | PASS |  |
| SLE 4442 card: reset + ATR, READ MAIN MEMORY at FC, outgoing data | `test_census_sle4442` | `sle44xx` | PASS | CLK 48.7 kHz (1,027 cycles per bit, high 10.26 us); START/STOP 5.14 us inside CLK high |
| SEGA Maple bus: two host frames (device request, get condition) | `test_census_maple_bus` | `maple_bus` | PASS | 2 Mbit/s inside a byte (25 cycles per bit), pattern edges 250 ns apart |
| CAN FD with bit-rate switch, 500 kbit/s / 2 Mbit/s (receiver modelled) | `test_census_canfd` | `can` | PASS | nominal 100 cycles, data 25 cycles, BRS 85, CRC delimiter 40 (sample point 80 %); sigrok does not check the CRC |
| FlexRay 10 Mbit/s: two static frames (8 and 2 payload bytes) | `test_census_flexray` | `flexray` | PASS | 5 cycles per bit, TSS 15 bits, BSS per byte; sigrok checks the header and frame CRCs |
| I2S transmitter, 16-bit stereo, six frames | `test_census_i2s` | `i2s` | PASS | SCK 35 cycles (1.4286 MHz), fs 44,642.86 Hz (+1.23 % from 44.1 kHz) |
| TDM4 audio transmitter, four frames | `test_census_tdm_audio` | `tdm_audio` | PASS | BCLK 16 cycles (3.125 MHz), 4 x 16-bit slots, fs 48,828 Hz (+1.73 % from 48 kHz) |
| XY2-100 transmitter, X axis, 16-bit position frames | `test_census_xy2_100` | `xy2-100` | PASS | CLOCK 25 cycles = 2.000 MHz, 100 kHz frames, parity computed on chip |
| XY2-100 transmitter, Y axis, 16-bit position frames | `test_census_xy2_100` | `xy2-100` | PASS | CLOCK 25 cycles = 2.000 MHz, 100 kHz frames, parity computed on chip |
| Digital caliper output, three frames | `test_census_caliper` | `caliper` | PASS | 13 us bits (650 cycles), 24-bit frames, mm and inch |
| Game Boy link (SPI mode 3, 8192 Hz), chip SO | `test_census_gameboy_link` | `spi` | PASS | SC 6104 cycles = 8191.35 Hz (-0.008 %), no CS |
| Game Boy link (SPI mode 3, 8192 Hz), partner SI | `test_census_gameboy_link` | `spi` | PASS |  |
| SD card CMD line at 400 kHz: CMD0, CMD8 -> R7 twice | `test_census_sd_cmd` | `sdcard_sd` | PASS | CLK 125 cycles = 400 kHz; card modelled; stretches where the host reads a byte joined |
| Oregon Scientific v3 OOK, THWR800 temperature message | `test_census_oregon` | `ook+ook_oregon` | PASS | Manchester 1024 bit/s (48,828-cycle cells), 24-bit preamble, v3 checksum by the host |
| cJTAG (IEEE 1149.7): escape, activation, OScan1 IDCODE read | `test_census_cjtag` | `cjtag` | PASS | TCKC 10 cycles = 5 MHz, 3 TCKC per TCK in OScan1; target modelled; TCKC stopped low where the host reads a byte (joined) |
| Qi (WPC) receiver packets: Signal Strength, Control Error | `test_census_qi` | `qi` | PASS | 2 kbit/s differential bi-phase (25,000-cycle bits, +/- 5 cycles), parity computed on chip |
| EM4305 reader downlink: Login, Write Word | `test_census_em4305` | `em4305` | PASS | 125 kHz field (400 cycles), 32-FC bits, 0 = 16 FC field + 16 FC gap, 60-FC first field stop |
| NEC IR transmitter (envelope, active low) | `test_census_ir_nec` | `ir_nec` | PASS | NEC: 9 ms / 4.5 ms leader, 562.5 us units, all exact to the cycle |
| RC-5 IR transmitter (envelope, active low) | `test_census_ir_rc5` | `ir_rc5` | PASS | half bit 44,444 cycles = 888.88 us (RC-5 888.89 us) |
| Sony SIRC IR transmitter (envelope, active low) | `test_census_ir_sirc` | `ir_sirc` | PASS | 2.4 ms header, 600 us unit, exact |
| RC-6 mode 0 IR transmitter (envelope, active low) | `test_census_ir_rc6` | `ir_rc6` | PASS | t = 22,222 cycles = 444.44 us, double-width toggle bit |
| ISO 14443A modified Miller, reader to card (REQA, 93 20) | `test_census_miller` | `miller` | PASS | 106 kbit/s: bit 472 cycles = 9.44 us, pause 2.5 us |
| PT2262 remote encoder, word 01f0ff1001f1 | `test_census_rc_encode` | `rc_encode` | PASS | alpha 50.2 us: short pulse 4 alpha, long 12 alpha, sync 4 + 124 alpha |
| Morse keyer, SOS at 1 ms per unit | `test_census_morse` | `morse` | PASS | unit patched from 60 ms (20 WPM) to 1 ms (1,200 WPM) for simulation length |
| EM4100 tag emulator (field-clocked, RF/64) | `test_census_em4100` | `em4100` | PASS | bit = 64 field periods (512 us at 125 kHz), clocked by the modelled reader field |
| S/PDIF transmitter, 6 stereo frames | `test_census_spdif` | `spdif` | PASS | UI 12 cycles = 240 ns, fs 32.552 kHz (+1.73 % from 32 kHz); sigrok syncs its clock on the first subframe |
| Stepper STEP/DIR, 5 up, 3 down, 2 up | `test_census_stepper_motor` | `stepper_motor` | PASS | 10,000 steps/s, STEP high 5 us, DIR setup 5 us |
| 4-bit Gray encoder, 20 up, 7 down, 3 up | `test_census_graycode` | `graycode` | PASS | one step per 20 us; every change is one line (the negative control flips two) |
| Wiegand 26-bit (H10301, FC 123, card 4567) | `test_census_wiegand` | `wiegand` | PASS | open collector, pulses 50 us, interval 500 us |
| PS/2 device: AA, host ED, FA, host 02, FA (open collector, host modelled) | `test_census_ps2` | `ps2` | PASS | device clock 12.5 kHz (40 us low / 40 us high); host-to-device bytes decoded too |
| AM2302/DHT22 host (open drain, sensor modelled) | `test_census_am230x` | `am230x` | PASS | start signal 1.004 ms; bits sampled 40 us after the rising edge |
| TI SDQ master: reset, CC F0 10 00 written (open drain, bq2023 modelled) | `test_census_sdq` | `sdq` | PASS | sigrok sdq at 1/t(SLOT) = 14,286 bit/s decodes the master's writes; its pulse-width rule reads every read slot as 1, so the reads are checked by onewire_link below |
| TI SDQ master: reads (1-Wire compatible link) | `test_census_sdq` | `onewire_link+onewire_network` | PASS | CRC-8 0x61 of F0 10 00, then memory bytes A0 A7; the network decoder restarts at each host readback, so its command names are not meaningful |
| SAE J1850 VPW transmitter, two frames | `test_census_j1850_vpw` | `sae_j1850_vpw` | PASS | 10.4 kbit/s: SOF 200 us, symbols 64/128 us exactly; CRC byte from the host |
| STM8 SWIM host: entry, WOTF and ROTF of SWIM_CSR (open drain, STM8 modelled) | `test_census_swim` | `swim` | PASS | entry 4 x 999.78 us + 4 x 499.90 us; low-speed bits 2.76 us, 0 low 2.50 us, 1 low 0.26 us; the read byte is ACKed by the host |

All 62 checks pass, each with its negative control failing as it should. The first 12 cover the shipped programs; the other 50 cover the protocol census ([`CENSUS.md`](./CENSUS.md)), where the decoder column lists the whole stack.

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
