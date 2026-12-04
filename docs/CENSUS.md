# Protocol census

Which protocols Plumb runs as lane firmware, how close to the real wire timing, and how strong
the evidence is for each. A row is only marked as running if a shipped program
(`firmware/programs/<name>.pasm`) drives or reads the pins at real-world timing at the 50 MHz
design clock and a test checks it. Protocols that do not fit are listed with the reason.

## Evidence levels

- **Proof**: Lean proves the program's waveform on the ISA model (`Plumb.Proofs.ShippedFirmware`;
  see `docs/WRITEUP.md` for exactly what each proof covers).
- **RTL lockstep**: a cocotb test runs the program on the RTL (`src/`) and compares every output
  pin on every cycle with the compiled Lean model (`plumb-golden`), while an independent model
  of the far end, written from the protocol's specification and not from the firmware, drives
  the inputs and checks the wire (values, framing and timing against the spec's limits).
- **sigrok**: the test's pin capture is also decoded by sigrok's own protocol decoder
  (`make sigrok-check`, `docs/SIGROK.md`), with a negative control: one bit cell is inverted and
  the expected decode must then fail.

Every census program is checked to assemble and fit the 64-word instruction memory
(`make verify-asm`). None of the census programs has a proof yet.

## How to run

- `make census`: every census test (`test/census_<name>.py`), RTL in Lean lockstep.
- `make test`: the main suite, which also runs a few fast census tests.
- `make sigrok-check`: both, with pin capture, then the sigrok decodes.

## Census

Timing is what the program produces at 50 MHz (one cycle = 20 ns), next to the specification's
value or limits.

| # | Protocol | Program | Role | Timing at 50 MHz vs spec | Evidence | Limits |
|---|---|---|---|---|---|---|
| 1 | DMX512-A (ANSI E1.11) | `dmx512_tx` | controller (TX) | bit 4.00 us (spec 4 us +/- 2 %); BREAK 176 us (>= 92 us); MAB 16 us (>= 12 us); 2 stop bits; BREAK to BREAK >= 1204.8 us (>= 1204 us) | RTL lockstep, sigrok `dmx512` | TX only (no RDM); DE pin not driven, tie the RS-485 driver enabled; packets longer than the 4-byte FIFO need streaming mode |
| 2 | MIDI 1.0 | `midi_tx` | MIDI OUT (TX) | 31,250 baud exactly, 1,600 cycles/bit (spec +/- 1 %); 8N1, bytes back to back | RTL lockstep, sigrok `midi` | TX only; the host builds messages (running status, SysEx); needs the usual MIDI OUT resistors/buffer |
| 3 | LIN 2.x | `lin_master_tx` | master: header + master-to-slave response | 19,201.2 baud, 2,604 cycles/bit (+0.006 %; master +/- 0.5 %); break 13 Tbit (>= 13); delimiter 1 Tbit (>= 1); inter-byte space 4 to 10 cycles | RTL lockstep, sigrok `lin` | firmware sends sync and computes the enhanced checksum; the host supplies the PID with its parity bits; classic checksum (IDs 0x3C/0x3D) not supported; does not read slave responses or monitor the bus |
| 4 | Modbus RTU | `modbus_rtu_tx` | master/client request (TX) | 19,201.2 baud 8E1 (+0.006 %); inter-character gap 45 to 48 cycles (< t1.5); silence after a frame 2.01 ms (>= t3.5 = 2.005 ms) | RTL lockstep, sigrok `modbus` | firmware computes even parity and CRC-16 (codec); TX only (no response parsing); fixed 19,200 baud 8E1 |
| 5 | Futaba S.BUS | `sbus_tx` | receiver output (TX), 16 channels + flags | 100,000 baud exactly (500 cycles/bit), inverted 8E2; 25-byte frame in 3.02 ms (fits the 7 ms high-speed and 14 ms periods); 37 extra low cycles between characters | RTL lockstep, sigrok `sbus_futaba` | firmware inverts and computes even parity; the host packs the 11-bit channels and paces frames; TX only |
| 6 | Microwire (93C46 serial EEPROM, x16) | `microwire_host` | host | SK 1 MHz, 500 ns high / 500 ns low (93LC46B-class: >= 450 ns, <= 1 MHz); DI setup 460 ns, hold 540 ns; DO sampled 960 ns after the rise; CS low >= 320 ns (>= 250 ns); SK low is longer between host chunks (static bus) | RTL lockstep, sigrok `microwire`+`eeprom93xx` | host sends start/opcode/address bits as chunks; reads up to 16 bits per transaction; the far-end limits are typical 93LC46B datasheet values, not re-checked against the PDF |
| 7 | MDIO (IEEE 802.3 clause 22) | `mdio_host` | station management (STA) | MDC 2.5 MHz, 400 ns per bit (spec max 2.5 MHz), 200 ns high / 200 ns low (>= 160 ns); 500 ns bit at byte boundaries; 32-bit preamble; read data sampled 380 ns after the MDC rise (PHY delay <= 300 ns) | RTL lockstep, sigrok `mdio` | clause 22 only (no clause 45); the frame must be queued whole (<= 4 bytes) |
| 8 | NES / Famicom controller | `nes_gamepad` | console (reads the pad) | LATCH 12 us, first CLK 6 us later, CLK 6 us low / 6 us high, 8 pulses (the console's own timing) | RTL lockstep, sigrok `spi`+`nes_gamepad` | standard pad only; one read per host byte (not free-running at 60 Hz) |
| 9 | TI TLC5620 DAC serial interface | `tlc5620_dac` | writer | CLK 1 MHz (max 1 MHz); DATA setup 480 ns, hold 520 ns (>= 50 ns); LOAD 520 ns after the last CLK fall; LOAD and LDAC pulses 500 ns (>= 250 ns) | RTL lockstep, sigrok `tlc5620` | write only; LDAC held high, outputs updated by an explicit LDAC command; limits as recalled from the datasheet, not re-checked |
| 10 | ST7735 TFT controller, 4-line serial | `st7735_lcd` | writer | SCL 12.5 MHz, 80 ns cycle (>= 66 ns), 40 ns high / 40 ns low; SDA setup 20 ns, hold 60 ns | RTL lockstep, sigrok `st7735` | write only (no RDDID/RAMRD); sustained rate limited by the host link, one streamed byte per 64 cycles (~0.78 Mbyte/s); limits as recalled, not re-checked |
| 11 | JTAG (IEEE 1149.1) | `jtag_host` | host driving the TAP | TCK 5 MHz, 100 ns high / 100 ns low; TMS/TDI setup 60 ns; TDO sampled 80 ns after the TCK fall | RTL lockstep (independent 16-state TAP model), sigrok `jtag` | TDO returns 8 bits per scan, so a 32-bit IDCODE takes 4 DR scans (skipping 0/8/16/24 bits), each Idle to Idle; no TRST/SRST |
| 12 | 3-wire SPI (half duplex, one SDIO line) | `spi3w_master` | master | SCK 5 MHz, mode 3, 100 ns high / 100 ns low; SDIO setup 80 ns; master releases SDIO 60 ns before the device's first drive edge; read sampled 80 ns after the fall | RTL lockstep (BMP280-style device), sigrok `spi` (SDIO as the single data line) | 1-2 byte reads per transaction; fixed mode 3 at 5 MHz |
| 13 | Atmel AVR PDI (ATxmega) | `avr_pdi` | programmer | PDI_CLK ~1 MHz (0.1..10 MHz allowed): 50 to 62-cycle cells, low 500 ns; 12-bit frames, even parity computed by the firmware; >= 16 idle clocks for PDI enable; reads after the device's guard time | RTL lockstep (independent PDI device: STCS/LDCS, guard time, reset key), sigrok `avr_pdi` | reads only after LDCS (no LD/LDS/REPEAT reads); the host sends the instruction bytes; physical layer only, no NVM programming sequence |
| 14 | I2S (Philips) | `i2s_tx` | bus master TX, 16-bit stereo | SCK 35 cycles (1.4286 MHz), low 18 / high 17 (both >= 0.35 T); SD changes 1 cycle and WS 6 to 7 cycles after SCK falls (<= 0.8 T); fs 44,642.86 Hz, +1.23 % from 44.1 kHz (nearest integer cell; 48 kHz would be +1.73 % or -1.36 %) | RTL lockstep, sigrok `i2s` | sample rate 1.23 % off nominal (50 MHz has no integer divider for audio rates); 16-bit words only; TX only; clock runs continuously, silence when the FIFO is empty; needs streaming mode |
| 15 | TDM audio (DSP mode A, TDM4) | `tdm_tx` | bus master TX | BCLK 16 cycles (3.125 MHz, 50 % duty); 1-bit FSYNC with 1-bit delay; 4 x 16-bit slots; fs 48,828.1 Hz, +1.73 % from 48 kHz | RTL lockstep, sigrok `tdm_audio` | sample rate 1.73 % off nominal; 4 slots x 16 bits fixed (TDM8 at 48 kHz needs a 12.288 MHz BCLK, about 4 cycles/bit, too fast); TX only; silence on underrun |
| 16 | XY2-100 (galvo scanner) | `xy2_100_tx` | controller TX, X and Y | CLOCK 25 cycles = 2.000 MHz exactly (240 ns high / 260 ns low); 20-bit frames at 100 kHz back to back; SYNC low on the parity bit; data changes 0 to 4 cycles after the rising edge | RTL lockstep, sigrok `xy2-100` (X and Y) | 16-bit position frames only (no 18-bit/command frames, no Z, no status input); single-ended, needs an external RS-422 driver; even parity computed on chip; clock stops when the FIFO is empty at a frame boundary; sigrok does not decode the last frame before the clock stops (the test's receiver checks all five) |
| 17 | Digital caliper clock/data output | `caliper_tx` | caliper emulator (source) | 13.00 us bits (650 cycles, 76.9 kHz clock); DATA set 324 cycles before each CLK rise; 24-bit frames of 312 us | RTL lockstep, sigrok `caliper` | no published spec: the format is the one sigrok decodes and timing is not checked against a spec; frame rate set by the host |
| 18 | Game Boy link cable | `gameboy_link` | internal-clock master, full duplex | SC 6,104 cycles = 8,191.35 Hz (-0.008 % from 8,192 Hz), 50 % duty; SO changes 1 cycle after SC falls; SI sampled 1 cycle after SC rises | RTL lockstep, sigrok `spi` (CPOL 1, CPHA 1, both directions) | internal-clock side only (no external-clock slave mode); one byte per host byte, received byte via HOST_TX |
| 19 | SD card bus, CMD line (identification mode) | `sd_cmd_host` | host | CLK 125 cycles = 400 kHz (low 1.24 us, high 1.26 us); 80 power-up clocks (>= 74); 9 clocks between commands (>= 8); waits up to 64 clocks for the response; a few cells stretched by up to 4 cycles, never shortened | RTL lockstep (card model checks CRC7 and timing), sigrok `sdcard_sd` | host computes CRC7; 48-bit responses only (no R2, no DAT lines); the clock stops while the host reads each response byte (SD allows a stopped clock); for sigrok the run stretches are joined across those pauses; 400 kHz only |
| 20 | SENT (SAE J2716), fast channel | `sent_tx` | sensor TX | tick 3.00 us exactly (150 cycles; spec +/- 20 %); sync 56 ticks; nibbles 12 + value ticks; low 5 ticks (>= 4); frames back to back | RTL lockstep only (sigrok has no SENT decoder) | host computes the CRC-4; no slow channel; between frames it sends 262-tick filler pulses, which act like a pause pulse: a receiver configured without pause pulses may flag them |
| 21 | ATA5577/T55xx RFID downlink (reader to tag) | `t55xx_writer` | reader (writer) | carrier 125 kHz exactly (400 cycles, 200/200); start gap 40.5 Tc (10..50); write gaps 24.5 Tc (8..30); bit 0 = 23.5 Tc of field (16..32), bit 1 = 55.5 Tc (48..64) | RTL lockstep (independent tag demodulator), sigrok `t55xx` | downlink only (no tag-to-reader demodulation: that needs an analog front end); fixed-bit-length encoding only; the pin is the carrier enable of an external coil driver |
| 22 | RC servo PWM (hobby convention) | `servo_pwm` | 4-channel pulse generator | frame exactly 20.000 ms (50 Hz); pulse 1.000 ms + 4 us x v (v = 0..250): 1.0 to 2.0 ms; channels in separate 2.5 ms slots | RTL lockstep, sigrok `pwm` (channels 0 and 2: 5 % / 10 % duty, 20.0 ms period) | one host byte per channel per frame (no byte: no pulse that frame); 4 us resolution; no formal spec, the 50 Hz / 1-2 ms convention |
| 23 | SLE 4442/4432 memory card | `sle4442_reader` | card reader (RST, CLK, open-drain I/O) | CLK 48.7 kHz, high 10.26 us / low 10.28 us; I/O changes 5.14 us from each CLK edge; START/STOP 5.14 us inside CLK high | RTL lockstep (card model: ATR, READ MAIN MEMORY, timing, contention), sigrok `sle44xx` | processing mode (write/erase clocking until I/O goes high) not implemented; read bytes come back one per host command; 64/64 words; limits (<= 50 kHz, >= 9 us phases) from memory, not re-checked against the datasheet |
| 24 | SEGA Maple bus (Dreamcast) | `maple_host` | host frame sender (SDCKA, SDCKB) | 2 Mbit/s inside a byte (25 cycles/bit, lines alternate clock/data); start/end pattern edges 250 ns apart; XOR checksum computed by the firmware | RTL lockstep (independent receiver), sigrok `maple_bus` | send only (device reply would need its own program); host must pace bytes to about 1 per 215 cycles; line coding from community documentation (no official spec) |
| 25 | CAN FD (ISO 11898-1:2015) | `canfd_tx` | transmitter, open drain | arbitration 500 kbit/s (100 cycles), data phase 2 Mbit/s (25 cycles), sample point 80 %; rate switches at the BRS and CRC-delimiter sample points; every edge on the bit grid | RTL lockstep (independent receiver: destuffing, fixed stuff bits, Gray stuff count, CRC-17, ACK), sigrok `can` with fast_bitrate | the host pre-computes stuffing, stuff count, fixed stuff bits and CRC-17: the firmware times bits and switches rates; no arbitration monitoring or error frames; CRC-17/stuff-count details from memory and not externally checked (sigrok's `can` does not check the CRC); test payloads avoid a sigrok destuffing bug in the CRC field |
| 26 | FlexRay | `flexray_tx` | controller TX (TxD, TxEN_n, slot trigger in) | 10 Mbit/s, 5 cycles/bit exactly; TSS 15 bits, FSS, BSS + 8 bits per byte, FES; TxEN_n low exactly TSS..FES | RTL lockstep (independent receiver with its own CRC-11/CRC-24), sigrok `flexray` (header and frame CRC OK) | frames <= 16 bytes (payload <= 8): the host link gives a byte per 64 cycles against one per 50 on the wire; host computes both CRCs; slot timing from an external trigger; one channel, static segment only, no wakeup/CAS symbols |

## Does not fit, or not done

These are counted as results, not as running protocols.

| Protocol | Why not |
|---|---|
| USB full speed (12 Mbit/s) | 50 MHz is not a multiple of 12 MHz: a bit is 4.17 cycles, so edges would sit on a 4/5-cycle pattern with 20 ns of jitter on an 83.3 ns bit, far outside USB 2.0's full-speed jitter budget (a few ns). Also one instruction per cycle leaves no time for NRZI, stuffing and CRC per bit. Low speed (1.5 Mbit/s, 33.33 cycles/bit) is shipped instead. |
| 100BASE-TX Ethernet | 125 Mbaud MLT-3 on a differential pair: 2.5 symbols per chip cycle, and three line levels; the pads are 2-level CMOS. 10BASE-T framing is shipped. |
| IEEE 1394 (FireWire) | S100 is 98.304 Mbit/s data-strobe on two differential pairs (about 2 bits per chip cycle), with analog three-level arbitration signalling the pads cannot produce. |
| LFAST (NXP/ST inter-processor link) | LVDS differential; the high-speed mode is 320 Mbit/s (6.4 bits per chip cycle). The pads are single-ended CMOS. |
| AC'97 | BIT_CLK comes from the codec at 12.288 MHz: 4.07 chip cycles per bit, sampled at 50 MHz with up to 20 ns of edge uncertainty on an 81 ns bit. Moving one bit needs at least two instructions (wait for the edge, then shift), leaving no cycles for the 256-bit frame's slot and tag bookkeeping or for fetching samples. It also uses 5 signals (BIT_CLK, SYNC, SDATA_OUT, SDATA_IN, RESET#), one more than a lane has. |
| Renesas AUD (Advanced User Debugger) | AUDCK, AUDSYNC and 4 data lines are 6 signals; a lane has 4 pins. Two lanes kept in step with events could split it; not attempted. |
| DCF77 time code | Fits the chip (100/200 ms carrier reductions from NOP/DJNZ loops), but one second is 5x10^7 cycles and a one-minute frame 3x10^9; the lockstep simulation runs about 3x10^4 cycles/s, so it cannot be tested at real timing. Not shipped untested. |
| DSI (Tridonic Digital Serial Interface, lighting) | Uses the same 1200 bit/s Manchester physical layer as DALI, one of the six blind-trial protocols; left out so the trial stays blind. |
| Qi (WPC) receiver-to-transmitter packets | 2 kbit/s differential bi-phase with odd parity per byte: the timing fits easily, but a lane needs registers for the bit, the delay count, the line level, the parity and the checksum, and has four (the codec's NRZI mode can hold the level, but FEED clears r3[0]). A version where the host supplies parity and checksum would fit; not done. |

Blind trial: `lpc`, `usb_power_delivery`, `dali`, `cec`, `ir_irmp` and `pjdl` were drawn for the
blind trial (`docs/blind-trial/`) and are deliberately not attempted here.
