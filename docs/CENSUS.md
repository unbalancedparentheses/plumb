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

## Does not fit

| Protocol | Why not |
|---|---|
