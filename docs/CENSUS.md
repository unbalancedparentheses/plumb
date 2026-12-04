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

## Does not fit

| Protocol | Why not |
|---|---|
