# Plumb — Project Roadmap

**Target:** Jane Street Protocol Emulator ASIC Competition  
**Deadline:** January 18, 2027 (winners announced early February 2027; March 2027 IHP CMOS5L shuttle; silicon expected ~Q1 2028)  
**Last updated:** December 2, 2026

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
- **Chip:** full 4-lane design in LambdaHDL; routed IHP 130nm GDS from a local LibreLane run (0 DRC, 0 LVS, 0 antenna, 10/10 Tiny Tapeout precheck, timing met at 50 MHz); 18/18 post-layout gate-level tests.
- **Verification:** 50+ Lean theorems with no `sorry`; 7 Yosys SAT equivalence checks; 21 SymbiYosys PDR properties; 100,668-cycle differential fuzzer; browser simulator checked against the Lean model.
- **Bit-stuffing proof generalized** (Dec 2): the USB stuffing rule is now proved for every codec state, not one example.
- **Write-up rewritten** (Dec 2): `docs/WRITEUP.md` separates what is proved, what is checked by tools, and what is only tested.

### Problems found on Dec 2
1. **CI has never run.** Every GitHub Actions run fails in 2 seconds because the account's Actions budget is exhausted. The GDS/precheck results exist only locally. Tiny Tapeout needs the `gds` workflow green.
2. **USB bit rate is wrong for real hardware.** The firmware sends one bit every 24 cycles; at the 50 MHz chip clock that is 2.08 Mbit/s, not 1.5 Mbit/s. The simulated USB host uses the same 24-cycle period, so tests did not catch it. Fix: 33 cycles/bit (1.515 Mbit/s, within USB's ±1.5%).
3. **Real USB enumeration is not implemented.** The firmware answers `SETUP` and `IN` only; a real PC also needs addressing, descriptors and DATA0/DATA1 toggling, which do not fit in 64 instructions. Plan: Plumb handles the wire, the Pico host supplies descriptors through the streaming FIFO.
4. **Ethernet runs at 1 Mbit/s, not 10.** The transmitter uses 25 cycles per Manchester half-bit; at 50 MHz that is 500 ns, and 10BASE-T needs 50 ns (2.5 cycles). The docs claimed 10 Mbit/s; they were wrong by 10×. A one-instruction-per-cycle bit loop cannot reach 2.5 cycles per half-bit, so **firmware cannot fix this**; it needs a hardware Manchester serializer in the codec (an RTL change, which means new proofs and a new GDS run). It also sends no link pulses, which a real card needs. At the TX→FCS lane handoff both lanes leave the pins undriven for 2 cycles.
5. **The ULX3S FPGA flow clocks Plumb at 25 MHz**, not 50 MHz, so every protocol would run at half speed on that board.
6. **Proof gaps** (documented in the write-up): the proved firmware was a set of smaller reference programs, not the shipped `.pasm` files; there is no single whole-chip refinement theorem.

### In progress
- Proofs for the shipped UART, SPI, I2C and WS2812B programs, with Lean as the firmware source of truth, and `verify_asm_match.py` checking the shipped `.pasm` files against it.
- USB and Ethernet transmitter properties, together with the USB timing fix (2 above).
- Whole-chip refinement theorem: `PlumbCore` matches the whole-chip model on every cycle.

### Hardware (new plan)
The ULX3S cannot be bought locally in Argentina or Spain in time. Plan: **Tang Nano 20K** (Gowin GW2AR-18, ~20.7K LUTs; Plumb needs ~11.7K), bought on Amazon.es in Barcelona together with a logic analyzer (DSLogic Plus or Kingst LA2016), a Raspberry Pi Debug Probe, a soldering iron, RJ45 modules with magnetics and optionally a Rigol DHO804. Pico 2 boards, USB isolators, wiring, the USB-Ethernet adapter and demo targets are bought in Buenos Aires. `docs/HARDWARE_BOM.md` still reflects the old plan.

### Next steps

| Owner | Task | Needs hardware | Estimate |
| --- | --- | --- | --- |
| Federico | Submit the Jane Street sign-up form (the final submission link arrives by that email) | No | Today |
| Federico | Decide: make the repo public now, or raise the Actions budget | No | This week |
| Federico | Buy the Barcelona hardware list; report the arrival date in Buenos Aires | — | This week |
| Claude | Port the FPGA flow to Tang Nano 20K with a 50 MHz PLL; fix the ULX3S clock | No | Hours |
| Claude | Get all GitHub Actions workflows green (after the CI decision) | No | 1–2 days |
| — | **Decided Dec 2:** no RTL change for Ethernet. Present Ethernet framing at 1 Mbit/s; 10BASE-T stretch goal not met; hardware serializer described as future work | — | Done |
| Claude | USB 33-cycle timing (in progress) | No | 1–2 days |
| Claude | USB enumeration with the Pico supplying descriptors | Partly | 1–2 weeks, risky |
| Claude | Merge proof work as each piece builds and passes the axiom audit | No | Days to 2 weeks |
| Claude | **Composed theorem, firmware to pins:** lift the shipped-firmware proofs to the whole-chip model (`stepChip`, `chipOutputs`), then compose with the whole-chip RTL theorem, so `uart_tx` on the actual `PlumbCore` design drives `uo_out[0]` with the exact UART waveform on every cycle | No | ~1 week |
| Claude + team | **New protocol after tapeout: SWD.** Write a Plumb SWD host (line reset, dormant-to-SWD wake-up and `TARGETSEL` for the RP2040/RP2350's multidrop SWD, request/turnaround/ACK/parity), prove its waveform in Lean, and read the `DPIDR` of a real Pico; stretch: write its RAM or flash it. Long bit sequences (the 128-bit selection alert) are streamed from the host through the FIFO. Video: new program, proof checks, load, works on hardware; the write-up records how long it took. Fallback: PS/2 | Partly (a Pico as the target) | ~1 week |
| Team | Bring-up on Tang Nano 20K: pins, USB electrical (and Ethernet to a real NIC if the serializer is added) | Yes | ~1 week |
| Team | Record demo video | Yes | 2–3 days |
| Team | Final write-up pass, make the repo public, submit | No | By Jan 18 |

**Schedule:** if the hardware is in Buenos Aires by about Dec 20, bring-up fits in late December and the video in early January. If it arrives later than early January, drop USB enumeration, show USB packets decoded on the logic analyzer instead, and put the time into the video.

---

## 10. Phase 2 — After January 18, 2027

- **Early February 2027:** Competition results announced.
- **Spring 2027 (Pipeline Reuse):** Apply Plumb's proven `Concrete + LambdaHDL + Lean 4 → SAT → GDS` flow to LambdaClass's flagship verified-silicon target: a **Lean-verified post-quantum signature verifier / crypto core** (e.g., hash-based XMSS/SLH-DSA or Poseidon2/BLAKE3 for Ethereum's PQ roadmap & leanVM) on Tiny Tapeout or wafer.space.
- **~Q1 2028:** TTIHP27a silicon arrives — run the exact same cocotb/lockstep test suite and USB/MitM demos on real Plumb silicon and publish bring-up results.
