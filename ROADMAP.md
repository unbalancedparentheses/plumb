# Plumb — Project Roadmap

**Target:** Jane Street Protocol Emulator ASIC Competition  
**Deadline:** January 18, 2027 (winners announced early February 2027; March 2027 IHP CMOS5L shuttle; silicon expected ~Q1 2028)  
**Last updated:** December 4, 2026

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
   - Firmware is written in **Lean 4** (programs as functions from program counter to instruction word) and as `.pasm` assembly, and proven directly against the Lean ISA model.
   - A front end in the style of LambdaClass's **Concrete** exists as a prototype (`Plumb.Concrete`); Concrete itself is not ready, so it is not on the critical path.
3. **RTL in LambdaHDL (`lean/` → `rtl/`)** — The full 4-lane chip hierarchy (`PlumbCore` + submodules) is written in **LambdaHDL** (`github.com/unbalancedparentheses/lambda-hdl`), statically verified acyclic & well-typed, proven cycle-exact against the Lean ISA model, and compiled to both SystemVerilog and FIRRTL 4.0 for Tiny Tapeout.
4. **Synthesis & Gate-Level Equivalence (`rtl/` → GDS)** — Yosys SAT equivalence verifies the post-synthesis gate netlist matches the LambdaHDL-generated RTL, followed by Tiny Tapeout LibreLane place-and-route, precheck, and gate-level simulation.

---

## 4. Week-by-Week Roadmap (Nov 27, 2026 → Jan 18, 2027)

> The original plan below assumed ULX3S boards shipped to Argentina. Hardware is now Tang Nano 20K boards bought in Barcelona; see Section 9 for the current status and plan.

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
| USB enumeration on a real PC needs host-assisted descriptors within USB's ~5 µs response window | High | Pico stages the next reply in the FIFO ahead of time; fallback is a logic-analyzer demo of valid packets |
| CI never ran (Actions budget exhausted); GDS only verified locally | High | Go public or raise the budget; get the `gds` workflow green well before freeze |
| 7 weeks, new team, Dec/Jan holidays | High | Recruit in Week 0; budget 50% capacity in Weeks 4–5; agree on Cut Order upfront |

---

## 9. Status and Plan (December 2, 2026)

### Done
- **Chip:** full 4-lane design in LambdaHDL; routed IHP 130nm GDS from a local LibreLane run (0 DRC, 0 LVS, 0 antenna, 10/10 Tiny Tapeout precheck, timing met at 50 MHz); 18/18 post-layout gate-level tests. Unchanged by everything below: all fixes so far are firmware, FPGA or proofs.
- **Verification baseline:** Lean proofs with no `sorry`; 7 Yosys SAT equivalence checks; 21 SymbiYosys PDR properties; 100,668-cycle differential fuzzer; browser simulator checked against the Lean model.
- **Write-up rewritten:** `docs/WRITEUP.md` separates what is proved, what is checked by tools and what is only tested; wrong claims corrected (see CHANGELOG).
- **Bit-stuffing proof generalized** to every codec state.
- **Shipped firmware proved:** `uart_tx`, `uart_rx`, `spi_master`, `i2c_master` and `ws2812_tx` are defined in Lean and proved as shipped (frame, idle, boot and multi-frame theorems). `make verify-asm` checks the `.pasm` files against Lean word for word. The boot proofs found and fixed a one-cycle glitch at start-up in `uart_tx` (TX line driven low) and `spi_master` (CS_n asserted). 18/18 cocotb tests pass after the fix.
- **FPGA:** Tang Nano 20K port (`make fpga-tn20k`): open Gowin flow, PLL at 49.5 MHz, 76% of LUTs, timing met (57.5 MHz max). Header pin numbers must be checked against the board before wiring. ULX3S flow now uses a 25→50 MHz PLL (it was running Plumb at 25 MHz), but on the ECP5 the design reaches only 43.2 MHz, so the ULX3S misses 50 MHz timing. The Tang Nano 20K is the bring-up board.
- **Firmware proofs reach the chip model's pins:** `chip_uartTx_frame` / `chip_uartTx_frames`, `chip_spiMaster_frame`, `chip_ws2812Tx_frame`, `chip_uartRx_frame` state the waveforms on `uo_out` / `ui_in` of the whole-chip model `stepChip`, whatever the other lanes do (`ChipFirmware.lean`). Not yet lifted: I2C (lane 0's output enables reach no pin; needs lane 2 or 3), boot through configuration mode, and the step to the RTL (waits for the whole-chip theorem).
- **Whole-chip refinement proved** (`ChipRefinement.lean`): from reset, for any input stream with `rst_n = 1`, the `PlumbCore` RTL's state matches `stepChip` and its `uo_out`, `uio_out` and `uio_oe` equal the model's on every cycle. No mismatch found.
- **Firmware to the RTL's pins** (`RtlFirmware.lean`, `rtl_uartTx_frame`): for any RTL state related to a chip state with `uart_tx` loaded in lane 0 and byte `b` at FIFO 0's head, bit 0 of the design's `uo_out` port is the UART waveform for `b` on every cycle of the frame, whatever the other lanes do. Still assumed, not proved: that the SPI load sequence reaches such a state.
- **USB timing fixed:** 33 cycles per bit (1.515 Mbit/s at 50 MHz, within USB's ±1.5%), a 2-bit-time turnaround, and tests that check every transition lands on the bit grid; 18/18 pass.
- **Ethernet TX timing proved** on the shipped `eth_10baset_stream_tx` (`StretchProofs.lean`): each data bit, the byte handoff, the frame end and staying quiet afterwards, at 1 Mbit/s.
- **Official Tiny Tapeout CI green** (Dec 2, run 46856149573): `gds`, `precheck` and `gl_test` pass on GitHub. It had never run: `src/config.json` was kept out by `.gitignore`, and the testbench connected power pins the IHP netlist does not have. The repo is public.
- **SPI, WS2812B and UART RX to the RTL's pins** (`rtl_spiMaster_frame`, `rtl_ws2812Tx_frame`, `rtl_uartRx_frame`), like UART TX.
- **UART TX proved from power-on reset** (`rtl_uartTx_from_reset`): the exact SPI load stream, then the UART waveform on the RTL's `uo_out[0]` from cycle 1094. Found: `uo_out[0]` is low for one cycle when the lanes start.
- **SWD host done in simulation** (`swd_host.pasm`, lane 2, 5.56 MHz): reads a simulated RP2040's `DPIDR` (19/19 tests); read transaction, failed ACK and boot proved on the ISA model (`SwdHost.lean`). Hardware needs a pull-down on SWCLK (the `uio` pads go Hi-Z in config mode) and a readback function in the Pico loader.
- **Signed up** for the competition (Dec 2); the final submission link arrives by email.
- **Tooling:** Nix shell now includes `gowin_pack`, `trellis` (`ecppll`, `ecppack`) and `openFPGALoader`.

### Decisions
- **Ethernet (Dec 2):** no RTL change. The transmitter runs at 1 Mbit/s (25 cycles per half-bit at 50 MHz; 10BASE-T needs 2.5), which firmware cannot fix. Ethernet is presented as framing at 1 Mbit/s; the 10BASE-T stretch goal is not met; a hardware serializer is future work.
- **Hardware:** Tang Nano 20K instead of ULX3S (not available locally in time). Bought on Amazon.es in Barcelona: 3× Tang Nano 20K, logic analyzer (DSLogic Plus or Kingst LA2016), Raspberry Pi Debug Probe, soldering iron, RJ45 modules with magnetics, optionally a Rigol DHO804. Bought in Buenos Aires: Pico 2 boards, USB isolators, wiring, USB-Ethernet adapter, demo targets.
- **Firmware language:** Lean 4 and `.pasm`. The Concrete front end is a prototype, off the critical path.

### Open problems
1. **Real USB enumeration** is not implemented (addressing, descriptors, DATA0/DATA1). Plan: Plumb handles the wire, the Pico supplies descriptors through the FIFO.
2. **From loading to protocol behavior.** The generic SPI loading theorem in `BootToPins.lean` covers any sequence of 0–64 instruction words on any lane. From reset the selected memory matches the firmware ROM, including its zero-filled tail. A shorter reload preserves the old words beyond the new program. UART TX has the complete reset-to-pin waveform proof. Each additional protocol still needs its own boot, input, routing and waveform argument.
3. **Lane symmetry and I2C.** Prove which lane renamings preserve execution when programs, FIFOs, host lane selections and pin routes move together. The event bus combines lanes by OR, while simultaneous codec requests have fixed lane priority. Start with codec-free I2C, route SDA and SCL to two bidirectional pads, and prove the shipped waveform on both `uio_out` and `uio_oe` and relate the ACK readback to the sampled SDA input.

### Match and beat the field (Dec 4)
A survey of 117 public entries (Escapement, MarcosAsh, soundgod10, mrnathanhumphrey, Wirelingo are the strongest) found that only Plumb proves what its protocols do, on the RTL itself. Everything the others have, we either match or answer with a Lean proof about the RTL. "Proved" below always means a Lean theorem that reaches the RTL through `ChipRefinement`.

| They have | Who | Plumb's answer | Chip change |
| --- | --- | --- | --- |
| "No pin edge is ever late, whatever program runs" | Escapement | **Lane timing isolation for every program:** a lane's pc, pins and timing depend only on its own program, its routed inputs, its events and its host data, never on another lane's program; plus the exact-cycle theorem `∑(1 + d)` for every straight-line block. Pin edges are not merely on time, they are at cycles we can compute | No |
| The chip refuses firmware whose timing it can't certify; a timing bug is an assembler error | MarcosAsh | **Verified timing checker** (`Plumb.Timing`): a Lean function from program and contract to a verdict, proved sound once for every program. Contracts state input assumptions too (transmitter rate, jitter), so it catches what deadline checkers cannot, such as the UART RX back-to-back bug. Wired into the assembler. Per-program proofs become `by decide` | No (host-side, not on-chip) |
| Routed netlist proved equal to the RTL | Escapement, MarcosAsh, Wirelingo | Yosys equivalence between `src/` and the routed netlist of the Tiny Tapeout CI run (`layout-cb02e83`), not only the synthesized one. **Done:** `make routed-equiv`, 4,808/4,808 points, 4/4 mutants killed (VERIFICATION.md section 5) | No |
| Every check shown to fail on a broken design; planted-bug campaigns | mrnathanhumphrey, Wirelingo | `make mutants`; survivors become tests | No |
| Held-out protocols drawn by public random beacon, sealed in advance | MarcosAsh, Escapement, soundgod10, Wirelingo | Blind trial: rules and candidate list hashed and committed before a drand round picks the protocols; fresh agents with no history write the firmware from the docs; checkers withheld; every result published | No |
| 44 to 90 protocol programs | soundgod10, Escapement | Census against sigrok's decoder list, written by agents, each run on RTL and gate level, each decoded by sigrok | No |
| sigrok decodes the chip's pins | soundgod10, Wirelingo | sigrok-cli decodes the waveforms of every protocol test, with a negative control | No |
| Timed gate-level simulation (slow-corner SDF) | Wirelingo | Item 3 above | No |
| Clock recovery at ±5% | mrnathanhumphrey | UART RX tolerance, proved (item 4) | No |
| Verification page generated from CI | soundgod10 | Evidence page on GitHub Pages built from CI results | No |
| One-command replay for judges | Wirelingo | `make replay` of one headline result | No |
| 10BASE-T at line rate | soundgod10, MarcosAsh, Escapement, Wirelingo | Needs a hardware serializer. **Decision before the RTL freeze** | Yes |
| USB device that enumerates | soundgod10; Wirelingo on FPGA | Pico supplies descriptors (Open problem 1) | No |
| FPGA bench against real devices | Escapement, MarcosAsh, Wirelingo | Tang Nano 20K bring-up | No |

**LambdaHDL improvements that none of them can match** (they use SystemVerilog or Hardcaml with SymbiYosys, whose results are tool verdicts, not theorems):
1. **Dependency analysis with a soundness proof:** a verified function over the circuit graph that says which inputs each output and register can depend on. For Plumb it gives lane isolation at the RTL level structurally, and it is reusable for any LambdaHDL design.
2. **Push-button induction inside Lean:** a tactic that proves an invariant of a LambdaHDL circuit by checking the reset state and one step with `bv_decide` (SAT, with the LRAT certificate checked by Lean's kernel). This does what SymbiYosys k-induction does, but the result is a Lean theorem that composes with the refinement proof, and it can quantify over the program memory like Escapement does.
3. **Verified rewrites** (Codex's mux tree): equivalence-proved alternative implementations the emitter can choose between for area or delay.

### Trusted base (Dec 4)
RTL-level theorems, including `chip_refines`, depend on `bv_decide`'s native axioms (`Lean.ofReduceBool` via the compiled LRAT checker), not only `propext`, `Classical.choice` and `Quot.sound`. The write-up discloses this; `make check-sorry` now counts them. To do: measure how many headline theorems depend on it, and replace `bv_decide` with kernel-checked proofs where feasible (smaller goals with `decide`, `omega` or structural lemmas), starting with `chip_refines`, which every RTL-level theorem inherits. A LambdaHDL induction tactic built on `bv_decide` would inherit the same trust; say so wherever it is used.

### In progress
- **Evidence that the tests and docs are strong enough** (Dec 4). None of these changes the chip; ideas taken from reviewing a competing entry (`josusanmartin/wirelingo`), which has them and lacks RTL-level proofs:
  1. **Mutation testing** (`make mutants`): plant one bug at a time in `src/*.sv` (and later in firmware and the assembler), run the cocotb suite on Verilator, and report which bugs no test catches. Each survivor becomes a new test or a documented reason it cannot be caught. Reported as killed/total in the write-up.
  2. **Blind protocol test**: write a spec for a protocol Plumb has never run, keep the checker out of the repo the implementer sees, and have a fresh agent (no conversation history) write the firmware from `docs/ISA.md`, the assembler and the simulator alone. Record the time taken, every gap it hit in the docs, and the hidden checker's result on RTL and gate level. Gaps found go into the docs.
  3. **Timed gate-level simulation**: run the protocol tests on the routed netlist with slow-corner SDF delays, and report the worst pin-timing error per protocol (today's gate-level tests use no delays).
  4. **UART RX clock tolerance** (found Dec 4): with frames sent back to back, the shipped `uart_rx` loses the second byte if the transmitter is even 1.3% fast (it is ready for the next start edge only at cycle 80, the end of the nominal frame; `uartRx_frame` assumes the line is high on cycles 78 and 79). Measured on the Lean model at four start phases: received at 8.0–8.5 clocks per bit, lost at 7.9. Sampling bit 7 outside the loop (9 words) widens this to 7.7–8.5 (3.9% fast to 5.9% slow) and publishes at cycle 70 instead of 77. Done: shipped, the three UART RX theorems re-proved, `uartRx_back_to_back` (a second START edge on any cycle ≥ 74 is caught), back-to-back test at ±3% (`test_02b`). To do: prove the tolerance range itself (every start phase, every byte pair) in Lean. Afterwards, the same timing contract for the other receivers, and a composition rule (TX contract meets RX contract) starting with UART TX → UART RX.

### Next steps

| Owner | Task | Needs hardware | Estimate |
| --- | --- | --- | --- |
| Federico | Buy the Barcelona hardware list; report the arrival date in Buenos Aires | — | This week |
| Federico | Merge `proofs/close-gaps` into `main` (pull request open; the public README on `main` is still the old one) | No | Today |
| Claude | Apply the generic loading proof to a second reset-to-pin protocol, then use the lane symmetry result to lift I2C to the bidirectional pads. Decide how to handle the one-cycle UART TX startup low for the demo. | No | Days |
| Claude + team | **New protocol after tapeout: SWD.** A Plumb SWD host (line reset, dormant-to-SWD wake-up and `TARGETSEL` for the RP2040/RP2350's multidrop SWD, request/turnaround/ACK/parity), proved in Lean, reading the `DPIDR` of a real Pico; stretch: write its RAM or flash it. Long sequences (the 128-bit selection alert) are streamed from the host through the FIFO. Video: new program, proof checks, load, works on hardware; the write-up records how long it took. Fallback: PS/2 | Partly (a Pico as target) | ~1 week |
| Claude | USB enumeration with the Pico supplying descriptors | Partly | 1–2 weeks, risky |
| Team | Bring-up on Tang Nano 20K: check header pins, USB electrical, SWD to a Pico | Yes | ~1 week |
| Team | Record demo video | Yes | 2–3 days |
| Claude | Mutation testing: `make mutants` over `src/*.sv`, survivors fixed or explained, count in the write-up | No | 2–3 days |
| Claude | UART RX: ship the 9-word receiver, re-prove, back-to-back test at ±3%, then a Lean theorem for the tolerance range | No | 2–3 days |
| Claude | Blind protocol test with a hidden checker; doc gaps it finds fixed | No | 2–3 days |
| Claude | Slow-corner SDF gate-level simulation of the shipped protocols; worst timing error per protocol | No | 2–3 days |
| Claude | Write-up: a per-protocol table of evidence level (proved / tested on RTL / gate level / timed gate level / FPGA), and a one-command replay of one headline result for judges | No | 1 day |
| Team | Final write-up pass, make the repo public, submit | No | By Jan 18 |

**Schedule:** if the hardware is in Buenos Aires by about Dec 20, bring-up fits in late December and the video in early January. If it arrives later than early January, drop USB enumeration, show USB packets decoded on the logic analyzer instead, and put the time into SWD and the video.

---

## 10. Phase 2 — After January 18, 2027

- **Early February 2027:** Competition results announced.
- **Spring 2027 (Pipeline Reuse):** Apply Plumb's proven `Concrete + LambdaHDL + Lean 4 → SAT → GDS` flow to LambdaClass's flagship verified-silicon target: a **Lean-verified post-quantum signature verifier / crypto core** (e.g., hash-based XMSS/SLH-DSA or Poseidon2/BLAKE3 for Ethereum's PQ roadmap & leanVM) on Tiny Tapeout or wafer.space.
- **~Q1 2028:** TTIHP27a silicon arrives — run the exact same cocotb/lockstep test suite and USB/MitM demos on real Plumb silicon and publish bring-up results.
