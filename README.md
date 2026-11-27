# Plumb

**An open-source, formally verified, cycle-exact 4-lane protocol emulator ASIC.**

Plumb is our entry for the [Jane Street Protocol Emulator ASIC Competition](https://blog.janestreet.com/protocol-emulator-asic-competition/) (deadline **January 18, 2027**, IHP 130nm CMOS5L via Tiny Tapeout, 8×4 tiles / ~1.0 mm²), built in Buenos Aires by the LambdaClass team and collaborators (kept in a private repo during development; open-sourced for final submission as allowed by Jane Street's rules).

> *Generating designs got cheap; verifying them did not.* Plumb pairs programmable protocol silicon with a machine-checked **Lean 4** proof chain—from **Concrete** & assembled protocol firmware waveforms through **Sparkle** RTL down to **Yosys SAT-proven** synthesized gates and **SymbiYosys k-induction**.

## Quick Start (Reproduce Everything)

```bash
# Enter reproducible Lean 4.32.1 + Sparkle + Verilator + Icarus + cocotb + Yosys + SymbiYosys + nextpnr shell
nix develop

# Run ALL verification layers:
#   1. Lean 4 specs, Sparkle RTL generation, & 18 formal theorems (0 sorryAx)
#   2. Tiny Tapeout src/ sync + strict `verilator --lint-only -Wall` (0 warnings)
#   3. Verified assembler match against Lean proven ROMs
#   4. Verilator + Icarus Verilog + cocotb + Lean 4 bit-exact lockstep across 9 tests (38,023 cycles)
#   5. Yosys synthesis + 6 SAT equivalence proofs (raw Sparkle === src/ === Gate Netlist)
#   6. Post-synthesis gate-level simulation with randomized ASIC FF power-up (38,023 cycles)
#   7. SymbiYosys unbounded k-induction safety proofs
make all

# Synthesize + Place & Route for ULX3S 85F FPGA (Lattice ECP5, 13% LUT4, 51.67 MHz)
make fpga-ulx3s
```

## Architecture

- **4 cycle-exact 16-bit protocol lanes** (`src/Plumb_RTL_plumbLane.sv` via Sparkle), each with 64 × 16-bit instruction memory (256 instructions total).
- **16×16 Pin Crossbar** (`src/Plumb_RTL_route16Sig.sv` via Sparkle) routing any lane to any of the 24 digital pins (`ui_in`, `uo_out`, `uio` + OE).
- **Shared CRC / LFSR / Line-Codec Engine** (`src/Plumb_RTL_plumbCodec.sv` via Sparkle): arbitrary 16-bit reflected polynomial (USB CRC5 `0x0014`, USB CRC16 `0xA001`), NRZI encode/decode, USB 6-ones bit-stuffing, and Manchester mode.
- **Inter-Lane Event Crossbar** (`src/Plumb_RTL_eventXbarSig.sv` via Sparkle) for concurrent multi-protocol bridging, half-duplex USB RX/TX handoff, protocol-aware MitM, and cycle-exact fault injection.
- **32-bit SPI Host Program Loader** (`firmware/rp2350_loader.py`) for the RP2350 / Tiny Tapeout demo board.
- **Software Stack:** Plumb ISA v1 assembler (`firmware/plumb_asm.py`), prototype **Concrete → Plumb** capability-checked compiler (`firmware/concrete/`), and protocol firmware (`firmware/programs/`: Bidirectional Low-Speed USB 1.1 HID RX/TX, UART TX/RX, Full-Duplex SPI Mode 0, Open-Drain I2C Master, and MitM Fault Injector).

## Proof Chain

```text
Concrete Protocol Programs (`firmware/concrete/*.con`) & Verified Assembly (`*.pasm`)
        ▲  capability-checked compilation + Lean 4 waveform proofs (`uartTx`, `uartRx`, `spiMaster`, `i2cMaster`, `mitm` for ∀ b : BitVec 8)
Lean 4 ISA & System Model (`Plumb.Spec.*`)   ◄── single source of truth
        ▲  proven cycle-exact by induction (`plumbLane_eq_spec`, `plumbCodec_eq_spec`, `route16Sig_eq_spec`)
Sparkle RTL (`Plumb.RTL.*`) ──► Tiny Tapeout `src/*.sv` (0 Verilator warnings)
        │  6 Yosys SAT proofs + SymbiYosys k-induction + 38,023-cycle Lean lockstep (Verilator, Icarus, Gate-Level)
        ▼
Gate Netlist ──► Tiny Tapeout IHP 130nm CMOS5L (24,894 prim cells, 4,634 FFs; ULX3S 85F 51.67 MHz)
```

## Documentation

- [docs/WRITEUP.md](./docs/WRITEUP.md) — Competition technical write-up draft (architecture, USB 1.1 HID & MitM demos, formal proof chain, AI disclosure).
- [docs/VERIFICATION.md](./docs/VERIFICATION.md) — Complete formal verification report (18 Lean theorems, 9/9 lockstep & gate-level tests, Yosys SAT, SymbiYosys, ULX3S P&R).
- [docs/info.md](./docs/info.md) — Tiny Tapeout datasheet & pinout table.
- [docs/ISA.md](./docs/ISA.md) — Frozen Plumb ISA v1 specification (16 opcodes, timing semantics, codec commands, host SPI protocol).
- [docs/ARCHITECTURE.md](./docs/ARCHITECTURE.md) — Tiny Tapeout `tt_um_plumb` pinout, Sparkle modules, and area budget.
- [ROADMAP.md](./ROADMAP.md) — Week-by-week plan to Jan 18, 2027, cut order, team roles, risks, and Phase 2.
- [docs/HARDWARE_BOM.md](./docs/HARDWARE_BOM.md) — Hardware shopping list ($784 must-have / $1,674 full lab) & Argentina shipping notes.
- [docs/SETUP_AND_SIGNUPS.md](./docs/SETUP_AND_SIGNUPS.md) — Competition sign-ups, tool installs, verified facts, and ecosystem contacts.

## Repository Layout

```text
plumb/
├── Makefile                    # One-command full verification & FPGA build targets
├── flake.nix                   # Reproducible Lean 4.32.1 + Sparkle + EDA devShell
├── info.yaml                   # Tiny Tapeout IHP CMOS5L 8x4 tile metadata
├── src/                        # Tiny Tapeout lint-clean SystemVerilog + config.json
├── lean/Plumb/
│   ├── Spec/                   # ISA, Codec, Crossbar, Full-Chip golden model
│   ├── RTL/                    # Sparkle synthesizable HDL modules
│   └── Proofs/                 # 18 machine-checked theorems + AxiomAudit
├── rtl/                        # Raw Sparkle RTL (`rtl/gen/`) + `tt_um_plumb.sv`
├── firmware/
│   ├── plumb_asm.py            # Plumb ISA v1 assembler
│   ├── rp2350_loader.py        # RP2350 / Pico 2 SPI host program loader
│   ├── concrete/               # Concrete -> Plumb capability-checked prototype compiler
│   └── programs/               # Bidirectional USB 1.1 HID, UART, SPI, I2C, MitM
├── scripts/
│   ├── sync_tt_src.py          # Syncs rtl/ -> Tiny Tapeout src/ (SAT-verified)
│   └── verify_asm_match.py     # Cross-checks assembler output vs Lean proven ROMs
├── test/
│   ├── tb.v / test.py          # Tiny Tapeout Icarus / GL testbench wrapper
│   ├── test_plumb.py           # 9-test cocotb + Lean 4 lockstep suite (38,023 cycles)
│   ├── Makefile / Makefile.gate# RTL (Verilator & Icarus) & randomized-FF gate sim
│   ├── run_yosys_checks.sh     # Synthesis stat + 6 SAT equivalence proofs
│   └── plumb_formal.sby        # SymbiYosys unbounded k-induction safety properties
└── fpga/ulx3s/                 # ULX3S 85F wrapper, LPF pinout, ECP5 P&R script
```
