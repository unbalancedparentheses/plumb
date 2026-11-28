# Plumb — Project Roadmap

**Target:** Jane Street Protocol Emulator ASIC Competition  
**Deadline:** January 18, 2027 (winners announced early February 2027; March 2027 IHP CMOS5L shuttle; silicon expected ~Q1 2028)  
**Last fact-checked:** November 26, 2026

---

## 1. Competition Constraints & Judging

| Parameter | Spec |
| --- | --- |
| **Challenge** | Open-source, general-purpose protocol emulator ASIC reprogrammable after fabrication for new protocols |
| **Process** | IHP 130nm CMOS5L via Tiny Tapeout (`ttihp-verilog-template`, `main` branch) |
| **Area** | Max **8×4 tiles** (32 tiles, ~1.0 mm²; budget ~1K logic cells/tile ≈ 32K cells total) |
| **Pins** | 24 digital (8 in, 8 out, 8 bidirectional) + clock + `rst_n`; 3.3V I/O on demo board |
| **Clock / I/O** | 60 MHz confirmed OK; ~66 MHz max output (estimated, not yet measured) |
| **Deliverables** | Public repo with RTL, tests, passing GDS + precheck, architecture/ISA docs, assembler + example programs, verification write-up (video optional) |
| **Prize** | Jane Street pays tapeout for ~4 winners; winners receive their chip on a Tiny Tapeout demo board |
| **Judging** | 1. Flexibility · 2. Protocols demonstrated · 3. Unique architecture · 4. Design & verification · 5. Heavily weighted write-up |

> **Why we stand out:** Formal proofs are *not* required, but Jane Street explicitly highlighted formal methods and verification as increasingly critical in the era of AI-assisted chip design. Competitors (e.g., *Metronome V4*, Tave La Rocque's entry) verify parts of the hardware or spec, not the full chain from protocol firmware down to gates. **Plumb** closes the full loop in Lean 4—and pairs it with a flexible multi-lane crossbar + MitM/fault-injection capability.

---

## 2. Architecture Overview

```text
                       ┌──────────────────────┐
                       │     RP2350 Host      │
                       │    Program Loader    │
                       │ (reloads after reset)│
                       └──────────┬───────────┘
                                  │
                                  ▼
             ┌─────────────────────────────────────────┐
             │      Shared Instruction Memory          │
             │    (IHP SRAM macro if area/timing ok)   │
             └────────────────────┬────────────────────┘
                                  │
       ┌──────────────────────────┴──────────────────────────┐
       ▼                                                     ▼
┌────────────────────────────────────┐        ┌──────────────────────────┐
│       Lanes ×2–4 (LambdaHDL)       │◄──────►│   Shared Codec Engine    │
│   Cycle-exact pin processors       │  bits  │  CRC / LFSR / Bit-stuff  │
│  (read/write pins, count cycles,   │        │   NRZ / NRZI / Manch.    │
│   wait on pin/timer/lane events)   │        └──────────────────────────┘
└────────┬──────────────────┬────────┘
         │ events           │ pins
         ▼                  ▼
┌────────────────┐  ┌──────────────────────────┐
│ Event Crossbar │  │       Pin Crossbar       │
│ Bridge / MitM /│  │   Any lane ◄──► any pin  │
│ Fault Inject   │  └────────────┬─────────────┘
└────────────────┘               │
                                 ▼
                  ┌────────────────────────────┐
                  │  24 Digital Pins (3.3V IO) │
                  └────────────────────────────┘
```

### Key Hardware Rules
- **Explicit reset everywhere:** ASIC flip-flops do not power up at zero; every stateful register resets cleanly from `rst_n`.
- **Stateless across deselection:** A deselected Tiny Tapeout design is powered down and loses memory; the RP2350 host reloads programs on every reset/select.
- **Keep lanes simple, keep proofs tractable:** Favor a clean, fixed-cycle-count ISA over an overly wide VLIW encoding so per-instruction timing is a theorem and RTL-vs-ISA proofs stay manageable within 7 weeks.
- **Shared sidecar, not per-lane copies:** One shared generic CRC/LFSR/line-codec unit saves area (~32K cells is tight) and avoids multiplying proof obligations.

---

## 3. End-to-End Proof Chain

1. **Lean 4 ISA Model (`lean/`)** — Executable, cycle-exact specification of lane state, instruction semantics, crossbar routing, and timing. Single source of truth for simulation, proofs, and software.
2. **Protocol Specs & Firmware (`lean/`, `firmware/`)** — Protocols (UART, SPI, I2C, low-speed USB) specified as cycle-level pin waveforms.
   - *Primary path:* Firmware written in LambdaClass's **Concrete** (`github.com/lambdaclass/concrete`) targeting Plumb's ISA, proven against the ISA model.
   - *Day-one fallback:* Hand-written Plumb assembly proven directly against the Lean ISA model (decouples chip delivery from Concrete backend work).
3. **RTL in LambdaHDL (`lean/` → `rtl/`)** — The full 4-lane chip hierarchy (`PlumbCore` + submodules) is written in **LambdaHDL** (`github.com/unbalancedparentheses/lambda-hdl`), statically verified acyclic & well-typed, proven cycle-exact against the Lean ISA model, and compiled to both SystemVerilog and FIRRTL 4.0 for Tiny Tapeout.
4. **Synthesis & Gate-Level Equivalence (`rtl/` → GDS)** — Yosys SAT equivalence verifies the post-synthesis gate netlist matches the LambdaHDL-generated RTL, followed by Tiny Tapeout LibreLane place-and-route, precheck, and gate-level simulation.

---

## 4. Week-by-Week Roadmap (Nov 27, 2026 → Jan 18, 2027)

> **Capacity note:** Weeks 4 and 5 span Christmas and New Year—plan for ~50% throughput there. Area, timing, and Tiny Tapeout GDS hardening are checked starting in **Week 1**, never left until the end.

| Week | Dates | Focus | Concrete Deliverables & Exit Criteria ("Done When") |
| --- | --- | --- | --- |
| **0** | Nov 27–29 | Recruit, sign up, order hardware, smoke-test flow | • Jane Street sign-up form submitted<br>• Recruiting post live; 2–3 collaborators lined up<br>• Must-have hardware ordered (ULX3S ×2, DSLogic Plus, Picos, adapters, targets)<br>• GitHub repo created from `ttihp-verilog-template` (8×4 tiles, Actions enabled)<br>• Everyone joins Tiny Tapeout Discord + Lean Zulip & installs Lean/LambdaHDL + OSS CAD Suite<br>• Spike: LambdaHDL "hello UART TX" compiles to Verilog & runs in Verilator |
| **1** | Nov 30–Dec 6 | Freeze ISA v1, test loop, template GDS green | • **ISA v1 frozen** (`docs/ISA.md` + executable Lean ISA model)<br>• Verilator + cocotb + Lean lockstep harness running on toy design<br>• `ttihp-verilog-template` passes GDS hardening + precheck at 8×4 tiles in CI<br>• Ken Pettit's IHP SRAM walkthrough evaluated; preliminary SRAM vs. DFF decision made |
| **2** | Dec 7–13 | Single lane end-to-end | • One LambdaHDL lane working in simulation, passing Lean lockstep<br>• UART TX/RX and SPI firmware programs running in sim against independent decoders<br>• First Yosys synthesis area report on IHP 130nm cells<br>• Basic assembler v0 translating readable mnemonics to machine code |
| **3** | Dec 14–20 | Crossbar, codec & FPGA bring-up | • Pin crossbar + shared CRC/LFSR/line-codec unit implemented and simulated<br>• I2C firmware program working in sim<br>• Assembler v1 + RP2350 loader prototype<br>• **First FPGA milestone:** single lane running on ULX3S 85F talking UART/SPI to real targets, decoded in sigrok/PulseView |
| **4** *(~50% cap)* | Dec 21–27 | Multi-lane, event crossbar & core proof start | • 2–4 lanes integrated with inter-lane event crossbar<br>• Lane-vs-ISA cycle-exact refinement proof actively underway in Lean<br>• SymbiYosys bounded proofs on crossbar, codec, and reset properties<br>• First full place-and-route (P&R) run with timing & area report at 60 MHz target |
| **5** *(~50% cap)* | Dec 28–Jan 3 | Low-speed USB & SRAM freeze | • **USB milestone:** low-speed USB keyboard enumerates on a real PC from the ULX3S FPGA (with 1.5k D− pull-up Pmod)<br>• Final SRAM macro decision locked; area and timing budget frozen<br>• Concrete backend go/no-go decision (keep or switch cleanly to proven assembly fallback) |
| **6** | Jan 4–10 | Close proofs, harden chip, MitM demo | • Core lane-vs-ISA Lean proof complete (plus UART/SPI/I2C firmware timing proofs)<br>• Yosys SAT equivalence passing between RTL and post-synthesis netlist<br>• **MitM / fault-injection demo** working via event crossbar (bridge + deterministic bit/CRC corruption)<br>• Post-synthesis **gate-level simulation** green (including random initial flip-flop reset tests)<br>• **Hard gate:** working chip with green Tiny Tapeout GDS + precheck |
| **7** | Jan 11–18 | Freeze, write-up, video & submit | • RTL frozen; final CI GDS + precheck green (with local LibreLane backup verified)<br>• Comprehensive public write-up (architecture, ISA, verification/proofs, AI-use disclosure as requested by Jane Street)<br>• Demo video recorded (USB keyboard + concurrent SPI/I2C/UART + MitM fault injection + sigrok captures)<br>• Public repo audited (reproducible tests, clean docs, assembler + examples)<br>• **Submitted via Jane Street final submission form on or before Jan 18, 2027** |

---

## 5. Cut Order & Non-Negotiables

If schedule, area, or proof complexity slips, cut strictly in this order:

1. **Cut USB proofs first** — Keep the working low-speed USB keyboard demo on FPGA/sim; drop proving USB bit-timing/NRZI end-to-end.
2. **Cut Concrete firmware proofs next** — Ship hand-written Plumb assembly proven directly against the Lean ISA model; document Concrete integration as follow-on work.
3. **Reduce lanes from 4 down to 2** — If 32K logic cells or 60 MHz timing closure won't close cleanly.

### Non-Negotiable Floor (Week 6 Gate)
By the end of **Week 6 (Jan 10, 2027)** we MUST have:
- A working, simulated multi-protocol chip with green Tiny Tapeout GDS + precheck.
- Core ISA-to-RTL proof + SAT netlist equivalence + proven UART/SPI/I2C firmware.
- Reproducible cocotb tests, assembler, example programs, and FPGA demo.

Everything beyond that floor (USB proofs, Concrete compiler backend, 4 lanes vs. 2) is upside that never jeopardizes shipping.

---

## 6. 7-Layer Testing & Verification Strategy

1. **Lean ISA Model (Reference)** — Executable cycle-accurate model; unit and property tests per instruction.
2. **Verilator + cocotb Lockstep** — Same inputs driven into RTL and Lean model; halt on first divergent cycle. Independent Python models of USB host, SPI flash, I2C devices, and UART so we never test our spec only against itself.
3. **SymbiYosys Formal Checks** — Bounded model checking for crossbar isolation, codec invariants, FIFO safety, and reset behavior over all inputs.
4. **Lean 4 Proofs** — LambdaHDL RTL refines the Lean ISA model cycle-for-cycle; core protocol firmware meets waveform timing specs.
5. **SAT Equivalence & Gate-Level Simulation** — Yosys equivalence check (RTL ≡ synthesized netlist) plus cocotb rerun on the post-synthesis netlist with randomized initial flip-flop states.
6. **FPGA Bring-Up** — Same RTL on ULX3S 85F talking to real USB host, SPI flash, I2C EEPROM/sensors, and RP2350 loader; verified with DSLogic Plus + sigrok/PulseView and Rigol scope.
7. **Tiny Tapeout CI (Every Push)** — Lean proofs + cocotb + GDS hardening + precheck in GitHub Actions (6-hour ceiling; local LibreLane hardening as backup). Broken proof blocks merge.

---

## 7. Team Roles

| Role | Ownership |
| --- | --- |
| **Lead & Spec (Federico)** | ISA freeze, Lean ISA model, proof architecture, scope cuts, recruiting, final narrative |
| **RTL & ASIC Flow** | LambdaHDL `PlumbCore`, lanes, crossbar, codec, IHP SRAM evaluation, synthesis, area/timing closure, GDS & precheck |
| **Verification** | Verilator + cocotb lockstep harness, SymbiYosys checks, gate-level sim, SAT equivalence, GitHub CI |
| **Firmware & Toolchain** | Assembler, RP2350 host loader, UART/SPI/I2C/USB/MitM programs, Concrete ISA backend |
| **Bring-Up & Write-Up** *(shared or 5th person)* | ULX3S demos, sigrok/scope captures, documentation, demo video, competition write-up |

- **With 3 people:** Merge Verification into RTL & ASIC Flow, and Bring-Up/Write-Up into Firmware & Toolchain.
- **Shared skill:** Everyone must be comfortable reading generated Verilog (used for waveform debugging in simulation and FPGA bring-up).

---

## 8. Risk Register

| Risk | Severity | Mitigation |
| --- | --- | --- |
| Cycle-exact Lean proofs outgrow design velocity | High | Freeze ISA in Week 1; prove one lane cleanly and instantiate/reuse across lanes |
| Generated HDL emits bloated Verilog for IHP 130nm | High | Synthesize through Tiny Tapeout flow in Week 0–1; optimize LambdaHDL IR / hand-tune problem blocks + Yosys SAT equivalence |
| 32K logic cells is tight; memory is expensive | High | Track area from Week 2; test IHP SRAM macro early (Ken Pettit guide); share one codec engine; fall back to 2 lanes |
| Low-speed USB timing on real pins & PCs | Medium | Simulate full enumeration first, then debug edges on ULX3S + scope with 1.5k D− pull-up Pmod; USB proofs are Cut #1 |
| Concrete custom ISA backend slips | Medium | Assembly-first proven fallback from Day 1; go/no-go gate in Week 5 |
| 7 weeks, new team, Dec/Jan holidays | High | Recruit in Week 0; budget 50% capacity in Weeks 4–5; agree on Cut Order upfront |

---

## 9. Immediate Next 7 Days (Week 0 Checklist — Updated Nov 27, 2026)

### Done (Week 0 Kickoff, Full LambdaHDL Migration & Competition 1000× Showcase)
- [x] **Toolchain & Smoke Test:** Reproducible `flake.nix` (Lean 4.32.1 + LambdaHDL + Verilator + Icarus + cocotb + Yosys + SymbiYosys + Z3 + nextpnr-ecp5) + LambdaHDL UART TX smoke test passing
- [x] **ISA v1 & Lean 4 Golden Model:** Frozen 16-opcode ISA (`docs/ISA.md`), 80-bit 32-bit CRC-32/NRZI/Manchester shared codec (15 commands `0x0..0xE`), executable Lean 4 spec (`Plumb.Spec.*`), and `plumb-golden` lockstep CLI
- [x] **Full-Chip LambdaHDL Hierarchy (`PlumbCore`) & Tiny Tapeout Top:** Entire 4-lane chip (lanes, shared 32-bit CRC-32 codec, 3×16×16 pin crossbars, event crossbar, 4×64×16 IMEMs, 32-bit SPI loader) generated by `LambdaHDL` to SystemVerilog + FIRRTL 4.0 + thin 41-line `tt_um_plumb.sv` + `info.yaml` (`8x4` tiles)
- [x] **Machine-Checked Lean 4 Proofs (44 Theorems, 0 `sorryAx`):** `eval_opt`, `plumbDesign_wf`, **certified Concrete→Plumb capability-checked compiler** (`Plumb.Concrete`: `concrete_cap_sound`, `concrete_fits_imem`, `concrete_uartTx_compiles`, `concrete_uartTx_rom_exact`, `concrete_rejects_missing_pins`), **certified 65,536-word ISA bijection** (`Plumb.Asm`), **6 direct `LambdaHDL` `PlumbCore` hardware refinement & safety theorems** (`plumbCore_init_safe`, `plumbCore_hassert_always_holds`, `plumbCore_cfgMode_hiz`, `plumbCore_runMode_cfg_immutable`, `plumbCore_outputs_eq_spec`, `plumbCore_streamMode_nonhalting`), **3 streaming FIFO proofs** (`rxFifoStepExpr_eq_spec`, `stepRxFifo_cnt_le_4`, `stepRxFifo_fifo_ordering`), `laneStepExpr_eq_spec`, sequential induction `plumbLaneMod_eq_spec` & `plumbCodecMod_eq_spec`, `route16Expr_eq_spec`, **`eth_crc32_universal_residue` (all $2^{32}$ states → `0xDEBB20E3`)**, `manchester_crc32_single_step`, `usb_crc16_universal_residue`, `usb_bitstuff_after_six_ones`, `manchester_codec_two_step`, universal 256-byte proofs (`uartTx`, `uartRx`, `spiMaster`, `i2cMaster`, `ws2812b`), `mitm_event_trigger_exact`, and 4 full-chip spec safety theorems
- [x] **Non-Halting 4-Deep Streaming Host RX FIFOs (`PlumbRxFifo` + SPI cmd `0x8` `stream_en`) + 21+4 Firmware Programs:**
  - **Dynamic Live-Streaming 10BASE-T Ethernet NIC (`"JANE STREET!"`):** 0 bytes hardcoded in IMEM, live SPI streaming with 0 pauses/jitter @ `10.000 Mbps` + live hardware IEEE 802.3 CRC-32 (`0xDEBB20E3`), leaving 2 lanes free! (Plus standalone 4-lane `"PLUMB!"` `.pcap` + SVG waveform)
  - **10BASE-T Manchester RX + Hardware CRC-32 Validator → Event Crossbar Bridge**
  - **ISO 11898 CAN 2.0A/B Open-Drain 5-Bit Bit-Stuffing Transceiver (`CRC-15`)**
  - **Low-Speed USB 1.1 Bidirectional HID Keyboard:** `SETUP → DATA0 → ACK`, `IN → DATA1` full 8-byte HID report + hardware CRC-16 + NRZI + 6-ones bit-stuffing
  - **Plus:** MitM Fault Injector, WS2812B, Dallas 1-Wire, Manchester Loopback, UART, SPI, I2C, and 4 capability-checked Concrete `.con` protocols
- [x] **Plumb Studio Browser Playground & GitHub Pages (`https://unbalancedparentheses.github.io/plumb/`):** Zero-install IDE with **custom editable live-stream UDP payload → Wireshark `.pcap`**, CAN 2.0A bit-destuffer, USB 1.1, MitM, and 4-Lane Kitchen Sink — cross-verified **bit-exact** against Lean 4 `plumb-golden` across **98,283 cycles** (`make verify-playground`)
- [x] **Tapeout-Ready Routed IHP 130nm CMOS5L GDS + 10/10 Precheck + Post-Layout `GL_TEST` (`LibreLane 3.1.0.dev4`, `docs/layout/`):** `8×4` tiles (`1.225 mm²`), **`51.954%` routing util**, `48,847` active cells (`4,808` FFs), `2.428 m` wire, `319,473` vias, **`17.80 mW`**, `0.252 mV` worst IR drop, **`0` Magic DRC, `0` OpenROAD DRC, `0` Netgen LVS, `0` antenna, `10/10` Tiny Tapeout Precheck ✅**, multi-corner post-layout OpenSTA **`+1.913 ns` slow (`55.3 MHz`) / `+6.771 ns` typ (`75.6 MHz`) / `+8.533 ns` fast** (`0` setup/hold violations), **`18/18` power-aware post-layout `GL_TEST` (`160,523` cycles, `0` divergences)**, and real routed die shot (`docs/layout/gds_render.png`)
- [x] **Full Verification Stack:** 18/18 Verilator + 18/18 Icarus `-g2012` + 18/18 randomized-FF gate-level + **18/18 power-aware post-layout IHP `GL_TEST`** (`160,523` cycles), 100,668-cycle C++ differential fuzzer (100% ISA coverage incl. 15/15 codec & 8/8 SPI cmds, 0 divergences), 7/7 Yosys SAT proofs, SymbiYosys `abc pdr` unbounded proof (21/21 assertions `PASS` in `2.23s`), `leanprof` runtime (2.13×) & proof-elab (2.64×) optimization pass, and ULX3S 85F ECP5 P&R
- [x] **Private GitHub Repo:** `unbalancedparentheses/plumb` (private during development; flip to public at submission) + living `CHANGELOG.md`

### Remaining Human / Ops & Next Engineering Actions
- [ ] **Federico (today):** Submit the Jane Street sign-up form (for competition updates)
- [ ] **Federico:** Post recruiting tweet (Buenos Aires / electronics & CS students) and line up 2–3 collaborators
- [ ] **Federico / Ops:** Order must-have hardware ($784: ULX3S 85F ×2, DSLogic Plus, Pico 2 ×3, USB-UART adapters, breakouts, targets) — 1–3 week shipping to Argentina
- [ ] **Everyone:** Join Tiny Tapeout Discord (`competitions` channel) and Lean Zulip
- [ ] **RTL Lead:** Read Ken Pettit's IHP CMOS5L SRAM macro walkthrough (optional upgrade if we want >64 instructions/lane)
- [ ] **Firmware Lead:** Test `usb_ls_rx.pasm` + `usb_ls_hid8_tx.pasm` and `eth_10baset_stream_*.pasm` against a real Linux PC on ULX3S 85F (`lsusb` + live keystrokes + live Wireshark Ethernet capture) and record competition demo video

---

## 10. Phase 2 — After January 18, 2027

- **Early February 2027:** Competition results announced.
- **Spring 2027 (Pipeline Reuse):** Apply Plumb's proven `Concrete + LambdaHDL + Lean 4 → SAT → GDS` flow to LambdaClass's flagship verified-silicon target: a **Lean-verified post-quantum signature verifier / crypto core** (e.g., hash-based XMSS/SLH-DSA or Poseidon2/BLAKE3 for Ethereum's PQ roadmap & leanVM) on Tiny Tapeout or wafer.space.
- **~Q1 2028:** TTIHP27a silicon arrives — run the exact same cocotb/lockstep test suite and USB/MitM demos on real Plumb silicon and publish bring-up results.
