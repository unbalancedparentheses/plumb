# Plumb

**An open-source, formally verified, cycle-exact 4-lane protocol emulator ASIC.**

Plumb is our entry for the [Jane Street Protocol Emulator ASIC Competition](https://blog.janestreet.com/protocol-emulator-asic-competition/) (deadline **January 18, 2027**, IHP 130nm CMOS5L via Tiny Tapeout, 8×4 tiles / ~1.0 mm²), built in Buenos Aires by the LambdaClass team and collaborators (kept in a private repo during development; open-sourced for final submission as allowed by Jane Street's rules).

> *Generating designs got cheap; verifying them did not.* Plumb pairs programmable protocol silicon with a machine-checked **Lean 4** proof chain (**34 theorems, `0 sorryAx`**)—from certified 65,536-word ISA bijection (`Plumb.Asm`) and **Concrete** / assembled protocol firmware waveforms through the full-chip **LambdaHDL** RTL hierarchy (`PlumbCore` + 4×`PlumbLaneStep` + 32-bit CRC-32 `PlumbCodecStep` + 3×`PlumbPinXbar` + `PlumbEventXbar` → SystemVerilog + FIRRTL 4.0) down to **IHP 130nm CMOS5L standard cells** (`37.6%` of `8×4`, `+7.74 ns` slow-corner slack @ 50 MHz), **Yosys SAT-proven** gates, **SymbiYosys IC3/PDR** unbounded proofs (`1.77s`), and **212,000+ cycles** of bit-exact Lean 4 lockstep verification.

## Try It Instantly in Your Browser (Zero Install)

Open **[Plumb Studio (`docs/playground/index.html`)](./docs/playground/index.html)** directly in any modern browser to edit `.pasm` firmware across all 4 lanes, zoom cycle-exact waveforms, inspect the 80-bit CRC-32 codec, and download a real Wireshark `.pcap` generated live by the simulated ASIC (verified **bit-exact** against Lean 4 `plumb-golden` across 56,067 cycles via `make verify-playground`)!

## Quick Start (Reproduce Everything)

```bash
# Enter reproducible Lean 4.32.1 + LambdaHDL + Verilator + Icarus + cocotb + Yosys + SymbiYosys + nextpnr shell
nix develop

# Run ALL verification layers:
#   1. Lean 4 specs, LambdaHDL full-chip SV + FIRRTL 4.0 emission, & 34 formal theorems (0 sorryAx)
#   2. Tiny Tapeout src/ sync + strict `verilator --lint-only -Wall` (0 warnings)
#   3. Verified assembler match against Lean proven ROMs + all 17 firmware programs
#   4. Verilator + Icarus Verilog + cocotb + Lean 4 lockstep across 15 tests (incl. 10BASE-T Ethernet & USB 1.1)
#   5. 100,074-cycle C++ differential fuzzer with 100% functional ISA coverage (incl. 15/15 codec cmds)
#   6. Yosys synthesis + 6 SAT equivalence proofs (raw LambdaHDL === src/ === Gate Netlist)
#   7. Post-synthesis gate-level sim with randomized ASIC FF power-up (all 15 tests)
#   8. SymbiYosys IC3/PDR unbounded safety proofs across all 4 lanes (1.77s)
make all

# Synthesize to real IHP 130nm CMOS5L standard cells (`ihp-sg13cmos5l`, typ & slow 1.08V/125C STA):
make synth-ihp

# Cross-verify Plumb Studio browser playground JS engine bit-for-bit vs Lean 4 golden (56,067 cycles):
make verify-playground

# Try the interactive Lean 4 golden simulator & ASCII logic analyzer on any .pasm or Concrete .con file:
python3 firmware/plumb_sim.py firmware/concrete/ws2812_tx.con --rx 0xA6 --cycles 150 --disasm

# Synthesize + Place & Route for ULX3S 85F FPGA (Lattice ECP5, 13% LUT4, 46.26 MHz)
make fpga-ulx3s
```

## Protocols Demonstrated (All Software-Loaded on Unchanged Silicon)

- **10BASE-T Ethernet II + IPv4 + UDP (`"PLUMB!"`)** *(Jane Street Stretch Goal #2)* — 4-lane Manchester transmitter at exact `10.000 Mbps` (`25 cyc/half-bit` @ `50 MHz`), zero-suppressed Event Crossbar streaming, live hardware **IEEE 802.3 CRC-32** FCS (`0xA85461C6`, magic residue `0xDEBB20E3`), seamless tri-state Lane 2 → Lane 3 handoff, and downloadable Wireshark capture ([`docs/captures/plumb_10baset_udp.pcap`](./docs/captures/plumb_10baset_udp.pcap))
- **Low-Speed USB 1.1 Bidirectional HID Keyboard** *(Jane Street Stretch Goal #1)* — `SETUP → DATA0 → ACK`, `IN → DATA1` with **full 8-byte HID Boot Keyboard Report**, hardware CRC-16 (`residue == 0xB001`), NRZI, and automatic 6-ones bit-stuffing
- **Protocol-Aware MitM & Cycle-Exact Fault Injection** — Inter-lane Event Crossbar glitch injection triggered on UART RX byte match while running concurrent SPI
- **WS2812B ("NeoPixel")** — Single-wire asymmetric pulse-width LED protocol (`T0H=5`, `T1H=11`)
- **Dallas 1-Wire (DS18B20)** — Single-pin bidirectional open-drain Reset + Presence + Write + Read
- **Hardware Manchester Codec (IEEE 802.3)** — End-to-end TX→RX loopback using shared codec mode `0x08`
- **UART TX/RX (8N1)**, **Full-Duplex SPI Master (Mode 0)**, **Open-Drain I2C Master**
- **4-Lane Simultaneous Execution** — UART + WS2812B + Open-Drain I2C + SPI running concurrently (both `.pasm` and capability-checked Concrete `.con`!)

## Documentation

- [docs/playground/index.html](./docs/playground/index.html) — **Plumb Studio:** zero-install browser IDE, logic analyzer, codec inspector, and `.pcap` exporter.
- [CHANGELOG.md](./CHANGELOG.md) — Chronological engineering log of ideas, architecture pivots, bugs caught mechanically, and verification milestones.
- [docs/WRITEUP.md](./docs/WRITEUP.md) — Competition technical write-up with embedded SVG logic-analyzer waveforms, proof chain, and AI disclosure.
- [docs/VERIFICATION.md](./docs/VERIFICATION.md) — Complete verification report (34 Lean theorems, 15 cocotb tests, 100k-cycle ISA coverage matrix, IHP 130nm CMOS5L synthesis/STA, Yosys SAT, SymbiYosys IC3/PDR, ULX3S P&R).
- [docs/info.md](./docs/info.md) — Tiny Tapeout datasheet & pinout table.
- [docs/ISA.md](./docs/ISA.md) — Frozen Plumb ISA v1 specification (16 opcodes, 15 codec commands incl. IEEE 802.3 CRC-32, host SPI protocol).
- [docs/ARCHITECTURE.md](./docs/ARCHITECTURE.md) — Tiny Tapeout `tt_um_plumb` pinout, LambdaHDL hierarchical modules, and IHP 130nm CMOS5L silicon area/timing budget.
- [ROADMAP.md](./ROADMAP.md) — Week-by-week plan to Jan 18, 2027, cut order, team roles, risks, and Phase 2.
- [docs/HARDWARE_BOM.md](./docs/HARDWARE_BOM.md) — Hardware shopping list ($784 must-have / $1,674 full lab) & Argentina shipping notes.
- [docs/SETUP_AND_SIGNUPS.md](./docs/SETUP_AND_SIGNUPS.md) — Competition sign-ups, tool installs, verified facts, and ecosystem contacts.
