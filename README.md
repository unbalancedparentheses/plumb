# Plumb

A programmable protocol emulator chip with a machine-checked RTL.

Plumb is our entry for the [Jane Street Protocol Emulator ASIC Competition](https://blog.janestreet.com/protocol-emulator-asic-competition/)
(IHP 130nm CMOS5L via Tiny Tapeout, 8×4 tiles, deadline January 18, 2027), built in Buenos Aires
by LambdaClass and collaborators.

Four lanes, each a small processor whose instructions all take one clock cycle, run protocol
programs loaded over SPI. They share a CRC and line-coding unit, reach any pin through crossbars,
and can signal each other on the next cycle. UART, SPI, I2C, low-speed USB, Ethernet framing (at 1 Mbit/s, not
yet 10BASE-T speed), CAN, 1-Wire and WS2812B all run as software on the same silicon, and a
[protocol census](./docs/CENSUS.md) adds 48 more protocols (DMX512, MIDI, LIN, Modbus RTU, MDIO,
JTAG, I2S, CAN FD, FlexRay, PS/2, NEC/RC-5 IR, S/PDIF, ...), each its own program at real-world
timing, tested in Lean lockstep against an independent far-end model and, for 46 of them, decoded
by sigrok.

The RTL is written in [LambdaHDL](https://github.com/unbalancedparentheses/lambda-hdl), a hardware
language embedded in Lean 4. Lean proves that the whole chip matches an executable model on
every cycle, and that the shipped UART, SPI, I2C and WS2812B programs produce exact waveforms;
for UART TX the proof reaches the RTL's output pin (87 audited headline theorems, no `sorry`).
The emitted Verilog is checked against the gate netlist with Yosys SAT,
21 safety properties are proved with SymbiYosys, and every protocol is tested in lockstep with
the Lean model down to the routed post-layout netlist. The layout passes DRC, LVS and the Tiny
Tapeout precheck, and Tiny Tapeout's own CI is green. Nothing has run on real hardware yet.
Every receiver (UART, Manchester, Ethernet, USB) is swept over transmitter frequency error and
edge jitter, 1,000 random frames at the key points, in lockstep with the Lean model; the UART
receiver's measured margin contains the range the timing checker proves
([`docs/JITTER.md`](./docs/JITTER.md)).

[`docs/WRITEUP.md`](./docs/WRITEUP.md) is the competition write-up. It explains the architecture
and says exactly what is proved, what is checked by tools, and what is only tested.

![Routed IHP 130nm die, 8×4 Tiny Tapeout tiles](./docs/layout/gds_render.png)

**[Explore the layout in 3D](https://gds-viewer.tinytapeout.com/?model=https://unbalancedparentheses.github.io/plumb/layout/tt_um_plumb.oas&pdk=ihp-sg13cmos5l)** (Tiny Tapeout GDS viewer). The GDS, OASIS, LEF,
gate-level netlist and parasitics of this layout are in the
[layout release](https://github.com/unbalancedparentheses/plumb/releases/tag/layout-cb02e83),
built by Tiny Tapeout's own CI ([run 46911267757](https://github.com/unbalancedparentheses/plumb/actions/runs/46911267757)).

## Try it in the browser

[Plumb Studio](https://unbalancedparentheses.github.io/plumb/) (or [`docs/playground/index.html`](./docs/playground/index.html))
runs the chip in the browser: edit lane programs, type a UDP payload and download the Ethernet
frames as a Wireshark `.pcap`, and step through the CAN, USB and fault-injection demos. Its
simulator is checked cycle-for-cycle against the Lean model (`make verify-playground`).

## Quick Start (Reproduce Everything)

```bash
# Shell with Lean 4.32.1, LambdaHDL, Verilator, Icarus, cocotb, Yosys, SymbiYosys, nextpnr
nix develop

# Run every verification layer:
#   1. Lean model, proofs (87 audited theorems, no sorry), SystemVerilog + FIRRTL emission
#   2. Sync Tiny Tapeout src/ and lint with `verilator --lint-only -Wall`
#   3. Assembler output matches the Lean reference programs; all 71 programs fit
#   4. 28 cocotb tests plus 7 from the census in lockstep with Lean, on Verilator and Icarus
#   5. 101,064-cycle differential fuzzer, Verilator vs Lean
#   6. 7 Yosys SAT equivalence checks (LambdaHDL output, src/, gate netlist)
#   7. Gate-level simulation with randomized flip-flop power-up
#   8. SymbiYosys PDR: 21 unbounded safety properties
make all

# Receive margin of every receiver: frequency error x jitter, in Lean lockstep (~1 h)
make jitter-sweep

# Synthesize to IHP 130nm standard cells, with typical and slow-corner timing
make synth-ihp

# Timing of the routed netlist: STA with its parasitics at slow/typ/fast, then the tests on
# the SDF-annotated netlist at 50 MHz (docs/TIMING_GL.md; gl-timed-full runs all tests)
make gl-timed

# Check every competition deliverable
make submission-check

# Check the browser simulator against the Lean model
make verify-playground

# Protocol census: 48 more protocols, one cocotb test each, in Lean lockstep (slow: tens of
# minutes; `make test` runs a fast subset, `make sigrok-check` decodes every capture with sigrok)
make census

# Run a program on the Lean model and print an ASCII waveform
python3 firmware/plumb_sim.py firmware/programs/ws2812_tx.pasm --rx 0xA6 --cycles 520 --disasm

# Place and route for the Tang Nano 20K FPGA (Gowin GW2AR-18)
make fpga-tn20k
```

## Protocols

All loaded as software; there is no fixed protocol hardware on the chip. Tested in simulation
against the Lean model and independent decoders; see the write-up for which are also proved.

- UART TX/RX, SPI master, open-drain I2C master, WS2812B, Dallas 1-Wire
- Low-speed USB 1.1 HID keyboard (stretch goal): `SETUP`/`IN` handling with an 8-byte report,
  hardware CRC-16, NRZI and bit-stuffing
- Ethernet frames (stretch goal, not yet met): Manchester-coded with a hardware CRC-32 FCS and the
  payload streamed from the host, but at 1 Mbit/s; 10BASE-T needs 10 Mbit/s, which needs a
  hardware serializer. Receive with CRC check, bridged to another lane.
- CAN 2.0A, open drain, with bit-stuffing
- Man-in-the-middle fault injection: one lane decodes, another corrupts a chosen bit
- Four protocols on four lanes at once
- [Protocol census](./docs/CENSUS.md): 48 more, from DMX512 and Modbus RTU to CAN FD, FlexRay,
  cJTAG and S/PDIF, with the timing each achieves against its spec, its evidence level and its
  limits, plus the protocols that do not fit and why

## Documentation

- [docs/playground/index.html](./docs/playground/index.html) — **Plumb Studio:** zero-install browser IDE, logic analyzer, codec inspector, and `.pcap` exporter.
- [CHANGELOG.md](./CHANGELOG.md) — Chronological engineering log of ideas, architecture pivots, bugs caught mechanically, and verification milestones.
- [docs/CENSUS.md](./docs/CENSUS.md) — Protocol census: every protocol, timing vs spec, evidence level, limits, and what does not fit.
- [docs/WRITEUP.md](./docs/WRITEUP.md) — Competition technical write-up with embedded SVG logic-analyzer waveforms, proof chain, and AI disclosure.
- [docs/layout/](./docs/layout/) — **Routed IHP 130nm CMOS5L GDS Sign-Off:** real die-shot PNG (`gds_render.png`), post-layout `metrics.json` (0 DRC, 0 LVS, 0 antenna, `+1.913 ns` slow / `+6.771 ns` typ setup slack @ 50 MHz), cell breakdown, and Verilator lint log.
- [docs/TIMING_GL.md](./docs/TIMING_GL.md) — **Routed-netlist timing:** OpenSTA on the routed netlist + SPEF (Fmax 55.3 MHz slow / 86.6 MHz typ / 131.5 MHz fast; 50 MHz met at every corner, 60 MHz at typ and fast only), and all 22 cocotb tests on the SDF-annotated routed netlist in Lean lockstep: 66/66 runs pass (slow 50 MHz, slow 60 MHz, fast 50 MHz), 0 setup/hold violations on 4,808 flip-flops (`make gl-timed`).
- [docs/VERIFICATION.md](./docs/VERIFICATION.md) — Complete verification report (87+ audited Lean theorems, 21 cocotb tests incl. post-layout power-aware `GL_TEST`, 100k-cycle ISA coverage matrix, routed IHP 130nm CMOS5L GDS/STA/DRC/LVS/Precheck, Yosys SAT, SymbiYosys IC3/PDR, FPGA P&R).
- [docs/JITTER.md](./docs/JITTER.md) — Receive margin under frequency error, jitter, duty-cycle distortion and glitches for every receiver, against the protocol specs, with plots.
- [docs/info.md](./docs/info.md) — Tiny Tapeout datasheet & pinout table.
- [docs/ISA.md](./docs/ISA.md) — Frozen Plumb ISA v1 specification (16 opcodes, 15 codec commands incl. IEEE 802.3 CRC-32, host SPI protocol).
- [docs/ARCHITECTURE.md](./docs/ARCHITECTURE.md) — Tiny Tapeout `tt_um_plumb` pinout, LambdaHDL hierarchical modules, and IHP 130nm CMOS5L silicon area/timing budget.
- [ROADMAP.md](./ROADMAP.md) — Week-by-week plan to Jan 18, 2027, cut order, team roles, risks, and Phase 2.
- [docs/HARDWARE_BOM.md](./docs/HARDWARE_BOM.md) — Hardware list for Tang Nano 20K bring-up: what is bought in Barcelona and what in Buenos Aires.
- [docs/SETUP_AND_SIGNUPS.md](./docs/SETUP_AND_SIGNUPS.md) — Competition sign-ups, tool installs, verified facts, and ecosystem contacts.

## License

Plumb is open source, dual-licensed under the [MIT License](./LICENSE-MIT) or the
[Apache License 2.0](./LICENSE-APACHE), at your option. This covers the RTL, the Lean model and
proofs, the firmware, the tools and the layout.

Unless you state otherwise, any contribution you submit for inclusion in Plumb is dual-licensed
as above, without any additional terms or conditions.
