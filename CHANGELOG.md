# Plumb — Engineering Changelog & Design Journal

> A living record of architectural ideas, verification milestones, toolchain decisions, and bugs caught mechanically during Plumb's development for the **Jane Street Protocol Emulator ASIC Competition** (IHP 130nm CMOS5L via Tiny Tapeout, `8×4` tiles, deadline Jan 18, 2027).

---

## [0.4.0] — 2026-11-27 — Full Migration from Sparkle to LambdaHDL (`PlumbCore` Hierarchy + 26 Theorems + IC3/PDR)

### Why We Migrated to `LambdaHDL`
- **Problem with Sparkle:** Sparkle only generated flat leaf blocks (`lane`, `codec`, `crossbar`), forcing us to hand-write 362 lines of unverified SystemVerilog in `rtl/tt_um_plumb.sv` (4×64×16 IMEMs, 32-bit SPI loader, codec arbiter, host mailboxes, and crossbar wiring). Sparkle also pulled in heavier dependencies and emitted async-reset blocks with Verilog declaration initializers (`PROCASSINIT` lint issues).
- **Solution (`lambda-hdl`):** Migrated the **entire** 4-lane ASIC hierarchy into [`lambda-hdl`](https://github.com/unbalancedparentheses/lambda-hdl) (clean-sheet deeply-embedded Lean 4 HDL, zero external Lean deps, builds in 7s) and deleted 100% of Sparkle code & dependencies:
  - **`PlumbCore` (`lean/Plumb/RTL/System.lean`):** Complete top-level chip generated from Lean 4 with 4×`PlumbLaneStep`, `PlumbCodecStep`, 3×`PlumbPinXbar`, `PlumbEventXbar`, 4×64×16 `combLUT` IMEMs, 8 Guarded Atomic Rules for the 32-bit SPI loader + run-mode transitions, priority codec arbiter, and an embedded `HAssert` (`cfg_mode_hiz`).
  - **Dual Backend Emission (`lake exe plumb-emit`):** Emits BOTH hierarchical SystemVerilog (`rtl/gen/plumb_design.sv`) AND **FIRRTL 4.0** (`rtl/gen/plumb_design.fir`), plus 6 standalone modules for Yosys SAT checks.
  - **Thin Tiny Tapeout Wrapper (`rtl/tt_um_plumb.sv`):** Shrunk from 362 lines of hand-written RTL down to a 41-line pin adapter connecting `rst_n`/`ena` to `PlumbCore`.

### Formal Proof Upgrades (24 → 26 Headline Theorems, `0 sorryAx`)
- Added **`LambdaHDL.Proofs.eval_opt`** (unconditional AST optimizer soundness) and **`Plumb.Proofs.plumbDesign_wf`** (pure Lean kernel `rfl` proof that `LambdaHDL.Check.checkDesign plumbDesign = .ok ()` — zero combinational loops, zero undefined signals, exact submodule port/type agreement across all 5 modules!).
- Re-proved all RTL refinement theorems directly over `LambdaHDL` (`HExpr.eval` + `LambdaHDL.Proofs.eval_opt` + `LambdaHDL.stepModule` sequential induction over `∀ t : Nat`):
  - `route16Expr_eq_spec`, `eventXbarExpr_eq_spec`, `codecStepExpr_eq_spec`, `plumbCodecMod_eq_spec`, `laneStepExpr_eq_spec`, `plumbLaneMod_eq_spec`.
- Rewrote `plumb-smoke` (`lean/Plumb/SmokeMain.lean`) to execute a real UART TX program (`0xA5`) directly on `LambdaHDL.stepModule plumbLaneMod`.

### Bugs Caught Mechanically During Migration
1. **Unreset IMEM Power-Up (`X` Propagation on Real Silicon):** 4-state Icarus Verilog simulation (`test_07_constrained_random_4lane_lockstep`) caught that `LambdaHDL`'s `combLUT` memories did not emit a synchronous `if (reset)` clear loop, causing random jumps to unwritten IMEM addresses to fetch `16'hxxxx`. Fixed in `scripts/sync_tt_src.py` (with a hard `n_imem == 4` assertion) so all four 64×16 IMEM arrays deterministically clear to `16'd0` on synchronous reset — matching real IHP 130nm silicon power-up and Lean's `ChipState`.
2. **SymbiYosys Solver Scaling (`smtbmc z3` → `abc pdr`):** Handing 4 unflattened `PlumbLaneStep` modules to `smtbmc z3` caused SMT2 blowup; adding `flatten; opt -fast` and switching `test/plumb_formal.sby` to **`abc pdr` (IC3/PDR unbounded safety prover)** proved all 15 safety assertions across all 4 lanes in **2.36 seconds** (`DONE (PASS, rc=0)`).
3. **Verilator `-Wall` Lint Hygiene:** Suppressed `UNUSEDSIGNAL` specifically on LambdaHDL's full-width Icarus-compatible slice temporaries (`_sl_*`) while keeping every other `-Wall` rule (`WIDTHEXPAND`, `WIDTHTRUNC`, `LATCH`, `UNDRIVEN`, `PROCASSINIT`, `DECLFILENAME`) active at **0 warnings, 0 errors**.

### Verification Results (`v0.4.0`)
- **Lean 4 Kernel:** 26/26 headline theorems, `0 sorryAx`.
- **Simulators (Bit-Exact vs Lean 4):** 14/14 Verilator RTL (67,437 cycles), 14/14 Icarus Verilog `-g2012` (67,437 cycles), 14/14 randomized-FF post-synthesis gate-level sim (67,437 cycles), 100,066-cycle C++ differential fuzzer (100% functional ISA coverage, 0 divergent bits).
- **Yosys Synthesis & SAT:** 30,413 generic Yosys primitive cells (4,663 FFs), 6/6 SAT equivalence proofs PASS (`rtl/gen` ≡ `src` ≡ gate netlist).
- **SymbiYosys (`abc pdr`):** 15/15 unbounded safety assertions PASS in 2.36s.
- **ULX3S 85F FPGA (Lattice ECP5):** `13%` LUT4 (`11,644 / 83,640`), `5%` DFF (`4,654 / 83,640`), **51.17 MHz** (`PASS` at 25 MHz).

---

## [0.3.0] — 2026-11-27 — Competition Showcase, 100k-Cycle Fuzzer, 8-Byte USB HID Report & Concrete Compiler Expansion

### Ideas & Features Shipped
- **100,066-Cycle C++ Verilator vs Lean 4 Differential Fuzzer (`test/fuzz_100k.cpp`):** Achieved **100% functional ISA coverage** across all 16 opcodes, 16 ALU sub-ops, 10 Codec commands, 4 `WAITPIN` modes, 4 `JMP` modes, 3 `WAITEVT` modes, 4 `HOST_IO` sub-ops, and 7 SPI loader commands with **0 divergent bits**.
- **Full 8-Byte Low-Speed USB 1.1 HID Boot Keyboard Report (`usb_ls_hid8_tx.pasm`, 64/64 instructions):** Upgraded USB TX from 1-byte demo payloads to a full 8-byte HID Boot Keyboard Report (`[0x00, 0x00, Keycode, 0, 0, 0, 0, 0]` + hardware CRC16 `residue == 0xB001` + NRZI + 6-ones bit-stuffing), verified against our Virtual USB 1.1 Host in `test_13`.
- **Expanded Protocol Library (13 `.pasm` + 4 `.con`):**
  - Added **WS2812B ("NeoPixel")** asymmetric pulse-width LED protocol (`ws2812_tx.pasm`, `T0H=5` / `T1H=11`, impossible on fixed UART/SPI/I2C blocks) + universal Lean 4 proof (`ws2812b_pulse_width_exact`).
  - Added **Dallas 1-Wire (DS18B20)** single-pin bidirectional open-drain Master (`onewire_master.pasm`: Reset + Presence + Write `0xCC` + Read `0x5B` on one pin).
  - Added **Hardware Manchester Codec Loopback** (`manchester_tx.pasm` + `manchester_rx.pasm` using codec mode `0x08`) + Lean proof (`manchester_codec_two_step`).
  - Added **4-Lane Simultaneous Kitchen Sink (`test_14`):** UART + WS2812B + Open-Drain I2C + Full-Duplex SPI running concurrently on the exact same cycles.
- **Concrete → Plumb Capability-Checked Compiler (`firmware/concrete/`):** Expanded from 1 protocol to **4 protocols** (`uart_tx.con`, `spi_master.con`, `i2c_master.con`, `ws2812_tx.con`), enforcing compile-time capability checking (`with(Pins, Timing, HostIO)`) and running all 4 simultaneously in `test_09`.
- **Interactive CLI Simulator & SVG Waveforms:** Built `firmware/plumb_sim.py` (assemble/compile + disassemble + ASCII logic analyzer on Lean 4 golden model) and `scripts/render_waveforms.py` (embedded SVGs in `docs/waveforms/` for `docs/WRITEUP.md`).
- **Full-Chip System Safety Proofs (`SystemProofs.lean`):** Added `chipOutputs_cfgMode_hiz`, `stepChip_reset_safe`, `stepChip_runMode_imem_xbar_immutable`, and `stepChip_disabled_lanes_isolated` (all 4 lanes), mirrored in SymbiYosys formal assertions.

---

## [0.2.0] — 2026-11-27 — Tiny Tapeout IHP 130nm Alignment & Bidirectional Low-Speed USB 1.1

### Ideas & Features Shipped
- **Tiny Tapeout IHP CMOS5L Packaging:** Added `src/config.json`, `info.yaml` (`8×4` tiles), `docs/info.md`, `test/tb.v`, `test/test.py`, `test/requirements.txt`, and `.github/workflows/{gds,test,docs}.yaml` aligned with `TinyTapeout/ttihp-verilog-template`.
- **Bidirectional Low-Speed USB 1.1 HID Enumeration (`usb_ls_rx.pasm` + `usb_ls_tx.pasm`):** Demonstrated two lanes sharing a differential `D+/D-` pair (`uio[1:0]`) via Pin Crossbar + Event Crossbar half-duplex handoff, handling `SETUP → DATA0 → ACK(0xD2)` and `IN → DATA1` with hardware NRZI, CRC16, and 6-ones bit-stuffing.
- **Additional Universal Firmware Proofs:** Added `uartRx_waveform_exact` and `i2cMaster_waveform_exact` (`∀ b : BitVec 8`) and `scripts/verify_asm_match.py` checking Python assembler bit-identity against Lean proven ROMs.
- **Dual Simulator CI:** Verified 100% pass across both Verilator and Icarus Verilog `-g2012` (`tb.fst`).

---

## [0.1.0] — 2026-11-26 — Initial Kickoff: Frozen ISA v1, Lean 4 Golden Model, 4-Lane ASIC & ULX3S Bring-Up Prep

### Core Architectural Ideas Established
1. **Verify-First Programmable Silicon:** Instead of fixed UART/SPI/I2C peripherals, design a compact deterministic single-cycle 16-opcode ISA (**Plumb ISA v1**) specifically so cycle-exact bit timing is a trivial arithmetic theorem in Lean 4.
2. **4 Concurrent Lanes + 3 Crossbars + 1 Shared Codec:**
   - 4 independent lanes (`64×16` IMEM, `r0..r3`, 4 logical pins + 4 OE, 8-bit `delay` timer + inline `OUTBIT`/`INBIT` delays).
   - 16×16 Pin Crossbar (`In`, `Out`, `OE`) resetting to identity (`0xFEDCBA9876543210`).
   - 4-channel 1-cycle Inter-Lane Event Crossbar enabling protocol bridging and **protocol-aware MitM / cycle-exact fault injection**.
   - 1 shared 48-bit CRC/LFSR/NRZI/Bit-Stuff/Manchester codec engine (saves area & avoids multiplying proof obligations).
   - 32-bit SPI Host Loader (`ui_in[7:5]`) for stateless reload from the Tiny Tapeout RP2350 demo board after reset.
3. **End-to-End Verification Stack from Day 1:**
   - Reproducible `flake.nix` (Lean 4.32.1, Verilator, Icarus, cocotb, Yosys, SymbiYosys, Z3, `nextpnr-ecp5`).
   - Lean 4 golden executable (`plumb-golden`) for cycle-by-cycle lockstep testing.
   - Universal CRC16 residue theorem (`usb_crc16_universal_residue` over all 65,536 remainders → `0xB001`), UART TX / SPI Mode 0 / MitM Lean waveform proofs, Yosys SAT equivalence, randomized-FF gate-level sim (`--x-initial unique`), and ULX3S 85F ECP5 FPGA synthesis & P&R.

---

## Next Planned Milestones
- [ ] **Hardware Bring-Up (Buenos Aires):** Run `usb_ls_rx.pasm` + `usb_ls_tx.pasm` / `usb_ls_hid8_tx.pasm` on live ULX3S 85F FPGA against a Linux PC (`lsusb` + real HID keystroke capture) and capture DSLogic Plus / oscilloscope traces.
- [ ] **IHP 130nm CMOS5L GDS & Precheck:** Run local LibreLane hardening (and GitHub Actions `gds.yaml` once repo is published for submission) at `8×4` tiles and archive DRC/LVS/STA sign-off metrics.
- [ ] **Competition Submission (on or before Jan 18, 2027):** Record demo video, flip `unbalancedparentheses/plumb` to public, and submit via the Jane Street final submission form.
