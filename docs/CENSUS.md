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

## Does not fit

| Protocol | Why not |
|---|---|
