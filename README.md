# Plumb

**An open-source, formally verified, cycle-exact 4-lane protocol emulator ASIC.**

Plumb is our entry for the [Jane Street Protocol Emulator ASIC Competition](https://blog.janestreet.com/protocol-emulator-asic-competition/) (deadline **January 18, 2027**, IHP 130nm CMOS5L via Tiny Tapeout, 8×4 tiles / ~1.0 mm²), built in Buenos Aires by the LambdaClass team and collaborators (kept in a private repo during development; open-sourced for final submission as allowed by Jane Street's rules).

> *Generating designs got cheap; verifying them did not.* Plumb pairs programmable protocol silicon with a machine-checked **Lean 4** proof chain—from **Concrete** & assembled protocol firmware waveforms through the full-chip **LambdaHDL** RTL hierarchy (`PlumbCore` + 4×`PlumbLaneStep` + `PlumbCodecStep` + 3×`PlumbPinXbar` + `PlumbEventXbar` → SystemVerilog + FIRRTL 4.0) down to **Yosys SAT-proven** synthesized gates, **SymbiYosys IC3/PDR** unbounded proofs, and **167,000+ cycles** of bit-exact Lean 4 lockstep verification.

## Quick Start (Reproduce Everything)

```bash
# Enter reproducible Lean 4.32.1 + LambdaHDL + Verilator + Icarus + cocotb + Yosys + SymbiYosys + nextpnr shell
nix develop

# Run ALL verification layers:
#   1. Lean 4 specs, LambdaHDL full-chip SV + FIRRTL 4.0 emission, & 26 formal theorems (0 sorryAx)
#   2. Tiny Tapeout src/ sync + strict `verilator --lint-only -Wall` (0 warnings)
#   3. Verified assembler match against Lean proven ROMs + all 13 firmware programs
#   4. Verilator + Icarus Verilog + cocotb + Lean 4 lockstep across 14 tests (67,437 cycles each)
#   5. 100,066-cycle C++ differential fuzzer with 100% functional ISA coverage
#   6. Yosys synthesis + 6 SAT equivalence proofs (raw LambdaHDL === src/ === Gate Netlist)
#   7. Post-synthesis gate-level sim with randomized ASIC FF power-up (67,437 cycles)
#   8. SymbiYosys IC3/PDR unbounded safety proofs across all 4 lanes (2.36s)
make all

# Try the interactive Lean 4 golden simulator & ASCII logic analyzer on any .pasm or Concrete .con file:
python3 firmware/plumb_sim.py firmware/concrete/ws2812_tx.con --rx 0xA6 --cycles 150 --disasm

# Synthesize + Place & Route for ULX3S 85F FPGA (Lattice ECP5, 13% LUT4, 51.17 MHz)
make fpga-ulx3s
```

## Protocols Demonstrated (All Software-Loaded on Unchanged Silicon)

- **Low-Speed USB 1.1 Bidirectional HID Keyboard** — `SETUP → DATA0 → ACK`, `IN → DATA1` with **full 8-byte HID Boot Keyboard Report**, hardware CRC16 (`residue == 0xB001`), NRZI, and automatic 6-ones bit-stuffing
- **Protocol-Aware MitM & Cycle-Exact Fault Injection** — Inter-lane Event Crossbar glitch injection triggered on UART RX byte match while running concurrent SPI
- **WS2812B ("NeoPixel")** — Single-wire asymmetric pulse-width LED protocol (`T0H=5`, `T1H=11`)
- **Dallas 1-Wire (DS18B20)** — Single-pin bidirectional open-drain Reset + Presence + Write + Read
- **Hardware Manchester Codec (IEEE 802.3)** — End-to-end TX→RX loopback using shared codec mode `0x08`
- **UART TX/RX (8N1)**, **Full-Duplex SPI Master (Mode 0)**, **Open-Drain I2C Master**
- **4-Lane Simultaneous Execution** — UART + WS2812B + Open-Drain I2C + SPI running concurrently (both `.pasm` and capability-checked Concrete `.con`!)

## Documentation

- [CHANGELOG.md](./CHANGELOG.md) — Chronological engineering log of ideas, architecture pivots, bugs caught mechanically, and verification milestones.
- [docs/WRITEUP.md](./docs/WRITEUP.md) — Competition technical write-up with embedded SVG logic-analyzer waveforms, proof chain, and AI disclosure.
- [docs/VERIFICATION.md](./docs/VERIFICATION.md) — Complete verification report (26 Lean theorems, 14 cocotb tests, 100k-cycle ISA coverage matrix, Yosys SAT, SymbiYosys IC3/PDR, ULX3S P&R).
- [docs/info.md](./docs/info.md) — Tiny Tapeout datasheet & pinout table.
- [docs/ISA.md](./docs/ISA.md) — Frozen Plumb ISA v1 specification (16 opcodes, timing semantics, codec commands, host SPI protocol).
- [docs/ARCHITECTURE.md](./docs/ARCHITECTURE.md) — Tiny Tapeout `tt_um_plumb` pinout, LambdaHDL hierarchical modules, and area budget.
- [ROADMAP.md](./ROADMAP.md) — Week-by-week plan to Jan 18, 2027, cut order, team roles, risks, and Phase 2.
- [docs/HARDWARE_BOM.md](./docs/HARDWARE_BOM.md) — Hardware shopping list ($784 must-have / $1,674 full lab) & Argentina shipping notes.
- [docs/SETUP_AND_SIGNUPS.md](./docs/SETUP_AND_SIGNUPS.md) — Competition sign-ups, tool installs, verified facts, and ecosystem contacts.
