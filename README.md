# Plumb

**An open-source, formally verified, cycle-exact 4-lane protocol emulator ASIC.**

Plumb is our entry for the [Jane Street Protocol Emulator ASIC Competition](https://blog.janestreet.com/protocol-emulator-asic-competition/) (deadline **January 18, 2027**, IHP 130nm CMOS5L via Tiny Tapeout, 8×4 tiles / ~1.0 mm²), built in Buenos Aires by the LambdaClass team and collaborators (kept in a private repo during development; open-sourced for final submission as allowed by Jane Street's rules).

> *Generating designs got cheap; verifying them did not.* Plumb pairs programmable protocol silicon with a machine-checked **Lean 4** proof chain—from protocol firmware waveforms through **Sparkle** RTL down to **Yosys SAT-proven** synthesized gates.

## Quick Start (Reproduce Everything)

```bash
# Enter reproducible Lean 4.32.1 + Sparkle + Verilator + cocotb + Yosys + SymbiYosys + nextpnr shell
nix develop

# Run ALL verification layers:
#   1. Lean 4 specs, Sparkle RTL generation, & 16 formal theorems (0 sorryAx)
#   2. Verilator + cocotb + Lean 4 bit-exact lockstep across 7 tests (21,421 cycles)
#   3. Yosys synthesis + SAT equivalence (RTL === Gate Netlist)
#   4. Post-synthesis gate-level simulation with randomized ASIC flip-flop init (21,421 cycles)
#   5. SymbiYosys k-induction safety proofs
make all

# Synthesize + Place & Route for ULX3S 85F FPGA (Lattice ECP5, 13% LUT4, 51.67 MHz)
make fpga-ulx3s
```

## Architecture

- **4 cycle-exact 16-bit protocol lanes** (`rtl/gen/plumb_lane.sv` via Sparkle), each with 64 × 16-bit instruction memory (256 instructions total).
- **16×16 Pin Crossbar** (`rtl/gen/plumb_pin_xbar.sv` via Sparkle) routing any lane to any of the 24 digital pins (`ui_in`, `uo_out`, `uio` + OE).
- **Shared CRC / LFSR / Line-Codec Engine** (`rtl/gen/plumb_codec.sv` via Sparkle): arbitrary 16-bit reflected polynomial (USB CRC5 `0x0014`, USB CRC16 `0xA001`), NRZI encode/decode, USB 6-ones bit-stuffing, and Manchester mode.
- **Inter-Lane Event Crossbar** (`rtl/gen/plumb_event_xbar.sv` via Sparkle) for concurrent multi-protocol bridging, protocol-aware MitM, and cycle-exact fault injection.
- **32-bit SPI Host Program Loader** (`firmware/rp2350_loader.py`) for the RP2350 / Tiny Tapeout demo board.
- **Assembler & Protocol Firmware** (`firmware/plumb_asm.py`, `firmware/programs/`): UART TX/RX, Full-Duplex SPI Mode 0, Open-Drain I2C Master, Low-Speed USB Differential TX (CRC16 + NRZI + bit-stuffing), and MitM Fault Injector.

## Proof Chain

```text
Protocol Waveforms (UART TX, SPI Mode-0 for all 256 bytes, MitM)
        ▲  proven in Lean 4 (`Plumb.Proofs.FirmwareProofs`)
Lean 4 ISA & System Model (`Plumb.Spec.*`)   ◄── single source of truth
        ▲  proven cycle-exact by induction (`plumbLane_eq_spec`, `plumbCodec_eq_spec`, `route16Sig_eq_spec`)
Sparkle RTL (`Plumb.RTL.*`) ──► SystemVerilog (`rtl/gen/*.sv` + `rtl/tt_um_plumb.sv`)
        │  Yosys SAT equivalence + SymbiYosys k-induction + 21,421-cycle Lean lockstep (RTL & Gate-Level)
        ▼
Gate Netlist ──► Tiny Tapeout IHP 130nm CMOS5L (24,894 prim cells, 4,634 FFs; ULX3S 85F 51.67 MHz)
```

## Documentation

- [ROADMAP.md](./ROADMAP.md) — Week-by-week plan to Jan 18, 2027, cut order, team roles, risks, and Phase 2 (post-quantum verifier).
- [docs/ISA.md](./docs/ISA.md) — Frozen Plumb ISA v1 specification (16 opcodes, timing semantics, codec commands, host SPI protocol).
- [docs/ARCHITECTURE.md](./docs/ARCHITECTURE.md) — Tiny Tapeout `tt_um_plumb` pinout, Sparkle modules, and area budget.
- [docs/VERIFICATION.md](./docs/VERIFICATION.md) — Complete formal verification report, theorem inventory, lockstep & gate-level metrics, and ULX3S P&R results.
- [docs/HARDWARE_BOM.md](./docs/HARDWARE_BOM.md) — Hardware shopping list ($784 must-have / $1,674 full lab) & Argentina shipping notes.
- [docs/SETUP_AND_SIGNUPS.md](./docs/SETUP_AND_SIGNUPS.md) — Competition sign-ups, tool installs, verified facts, and ecosystem contacts.

## Repository Layout

```text
plumb/
├── Makefile                    # One-command full verification & FPGA build targets
├── flake.nix                   # Reproducible Lean 4.32.1 + Sparkle + EDA devShell
├── info.yaml                   # Tiny Tapeout IHP CMOS5L 8x4 tile metadata
├── lean/Plumb/
│   ├── Spec/                   # ISA, Codec, Crossbar, Full-Chip golden model
│   ├── RTL/                    # Sparkle synthesizable HDL modules
│   └── Proofs/                 # 16 machine-checked theorems + AxiomAudit
├── rtl/
│   ├── gen/                    # Sparkle-generated SystemVerilog
│   └── tt_um_plumb.sv          # Tiny Tapeout 4-lane top-level ASIC
├── firmware/
│   ├── plumb_asm.py            # Plumb ISA v1 assembler
│   ├── rp2350_loader.py        # RP2350 / Pico 2 SPI host program loader
│   └── programs/               # UART TX/RX, SPI, I2C, Low-Speed USB, MitM
├── test/
│   ├── test_plumb.py           # 7-test cocotb + Verilator + Lean 4 lockstep suite
│   ├── Makefile / Makefile.gate# RTL & randomized-FF gate-level simulation
│   ├── run_yosys_checks.sh     # Synthesis stat + SAT equivalence proofs
│   └── plumb_formal.sby        # SymbiYosys k-induction safety properties
└── fpga/ulx3s/                 # ULX3S 85F wrapper, LPF pinout, ECP5 P&R script
```
