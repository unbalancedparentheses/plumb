# Plumb: A Formally Verified, Cycle-Exact 4-Lane Protocol Emulator ASIC

> *Jane Street Protocol Emulator ASIC Competition — Technical Write-Up (Draft v1)*  
> **Target Process:** IHP 130nm CMOS5L (`ihp-sg13cmos5l`) via Tiny Tapeout (`8×4` tiles, ~1.0 mm², 24 digital I/Os)  
> **Team:** LambdaClass & collaborators, Buenos Aires, Argentina  
> **Repository:** Open-source (developed privately during bring-up; published for final submission)

---

## 1. Thesis: Generating Designs Got Cheap; Verifying Them Did Not

A general-purpose protocol emulator faces two opposing pressures:

1. **Flexibility:** Fixed UART, SPI, and I2C peripherals cannot adapt after tapeout when a user invents a new wire protocol, changes framing, or needs cycle-accurate fault injection.
2. **Trust:** Programmable silicon is notoriously easy to get subtly wrong—off-by-one shift edges, bit-stuffing drift across CRC boundaries, crossbar glitches during host loading, or flip-flops powering up non-zero on real ASIC silicon.

**Plumb** resolves both with a single design decision: **design the ISA and microarchitecture specifically for machine-checked proof in Lean 4**, and generate the entire synthesizable 4-lane chip hierarchy directly from the same Lean 4 codebase via **LambdaHDL** (emitting both SystemVerilog and FIRRTL 4.0).

Instead of writing Verilog first and bolting on tests later, Plumb's **Lean 4 executable ISA specification** is the single source of truth from which we prove:

- **Upward (Firmware → Wire Waveforms):** Actual 16-bit Plumb firmware programs produce mathematically exact UART TX, UART RX, SPI Mode-0, Open-Drain I2C, WS2812B, and MitM waveforms across **all 256 possible payload bytes (`∀ b : BitVec 8`)**.
- **Downward (ISA → LambdaHDL RTL → Gates):** Every LambdaHDL hardware module (`PlumbLaneStep`/`PlumbLane`, `PlumbCodecStep`/`PlumbCodec`, `PlumbPinXbar`, `PlumbEventXbar`, and the full 4-lane `PlumbCore`) is statically verified acyclic & well-typed (`plumbDesign_wf`), proven cycle-exact through `LambdaHDL`'s AST optimizer (`eval_opt`) and mathematical induction over **`∀ t : Nat`**, then proven **SAT-equivalent** through Yosys sanitization and gate synthesis, and finally verified by **SymbiYosys IC3/PDR unbounded safety proofs** and **167,000+ cycles** of bit-exact Lean 4 lockstep simulation across Verilator, Icarus `-g2012`, randomized-FF gate netlists, and a 100k-cycle C++ differential fuzzer.

---

## 2. Architecture: Why 4 Cycle-Exact Lanes + 3 Crossbars Beat Fixed Peripherals

```text
                    RP2350 / Tiny Tapeout Demo Board Host
             (32-bit SPI Program Loader on ui_in[7:5], uo_out readback)
                                      │
                                      ▼
   ┌────────────────────────────────────────────────────────────────────┐
   │                        tt_um_plumb (IHP 130nm)                     │
   │                                                                    │
   │  ┌─────────────┐  ┌─────────────┐  ┌─────────────┐  ┌───────────┐  │
   │  │   Lane 0    │  │   Lane 1    │  │   Lane 2    │  │  Lane 3   │  │
   │  │ 64×16 IMEM  │  │ 64×16 IMEM  │  │ 64×16 IMEM  │  │64×16 IMEM │  │
   │  │ r0..r3, dly │  │ r0..r3, dly │  │ r0..r3, dly │  │r0..r3, dly│  │
   │  └──────┬──────┘  └──────┬──────┘  └──────┬──────┘  └─────┬─────┘  │
   │         └────────────────┴────────┬───────┴───────────────┘        │
   │                                   │                                │
   │        ┌──────────────────────────┼──────────────────────────┐     │
   │        ▼                          ▼                          ▼     │
   │ ┌─────────────────┐    ┌────────────────────┐    ┌───────────────┐ │
   │ │ Shared Hardware │    │  4-Channel Event   │    │  16×16 Pin    │ │
   │ │ CRC/LFSR/Codec  │    │  Crossbar (1-cyc)  │    │  Crossbar ×3  │ │
   │ │ CRC5/16, NRZI,  │    │ Bridge / MitM /    │    │ (In, Out, OE) │ │
   │ │ Bit-Stuff, Manch│    │ Fault Injection    │    │ Any lane↔pin  │ │
   │ └─────────────────┘    └────────────────────┘    └───────┬───────┘ │
   └──────────────────────────────────────────────────────────┼─────────┘
                                                              ▼
                        24 Digital Pins (8 in, 8 out, 8 bidir + OE)
```

### Key Architectural Choices

1. **Deterministic Single-Cycle ISA (`Plumb ISA v1`, 16 Opcodes):**
   Every instruction executes in **1 clock cycle**, with an explicit 8-bit `delay` counter (and inline 6-bit delays on `OUTBIT` and `INBIT`) rather than caches, pipelines, or branch predictors. Cycle-exact bit timing is a pure arithmetic property of the instruction stream—making both protocol timing and Lean 4 waveform proofs trivial to reason about.
2. **4 Independent Lanes (`4 × 64 × 16-bit` IMEM):**
   Up to four completely independent protocols run simultaneously (e.g., UART RX + MitM fault injector + SPI Master + I2C Master), OR two lanes team up on a bidirectional high-complexity protocol (e.g., Lane 2 USB RX + Lane 3 USB TX).
3. **Full 16×16 Pin Crossbar (`In`, `Out`, `OE`):**
   Any lane's 4 logical I/Os can be routed to any physical pin at runtime without recompiling firmware. Two lanes can even share a bidirectional differential pair (`uio[0..1]` for Low-Speed USB `D+/D-`) with strict half-duplex Hi-Z turnaround (`SETOE 0x0, 0x3`).
4. **Shared CRC / LFSR / Line-Codec Engine:**
   Bit-banging USB CRC16, NRZI, and 6-ones bit-stuffing purely in software burns instructions and introduces timing jitter. Plumb's shared 48-bit codec engine executes arbitrary 16-bit reflected CRC/LFSR steps (`poly = 0x0014` for USB CRC5, `0xA001` for USB CRC16), NRZI encode/decode, automatic 6-ones bit-stuff detection (`stuffReq`), `STUFF_BIT` (toggles NRZI without touching CRC!), and Manchester encoding in **1 clock cycle**.
5. **Inter-Lane Event Crossbar:**
   A 4-channel combinational OR event bus lets one lane wake or trigger another lane on the exact next clock cycle (`EVTOUT` → `WAITEVT`/`READEVT`). This enables protocol bridges, half-duplex RX/TX coordination, and **cycle-exact hardware Man-in-the-Middle (MitM) fault injection**—a use case beyond standard serial bridges.
6. **ASIC-Safe Power-Up & Host Reloading:**
   Because ASIC flip-flops do not power up at zero and deselected Tiny Tapeout projects lose state, every register resets cleanly from `rst_n` (verified under Verilator `--x-initial unique` randomized FF power-up), and `cfg_mode` (`ui_in[7]=1`) forces `uio_oe == 8'h00` unconditionally while the RP2350 host streams programs over SPI.

---

## 3. Protocols & Headline Demos

All protocols below run as **reprogrammable software** loaded over SPI after reset—no fixed UART, SPI, I2C, or USB hardware blocks exist on the chip:

| Protocol / Demo | Lanes Used | IMEM Size | Key Hardware Features Exercised |
| --- | --- | --: | --- |
| **Low-Speed USB 1.1 Full 8-Byte HID Boot Keyboard Report** *(Headline)* | Lane 2 (RX) + Lane 3 (TX) | 37 + 64 inst | Differential `D+/D-` on `uio[1:0]`, Pin Crossbar bus sharing, Event Crossbar half-duplex handoff, hardware NRZI decode/encode, reflected USB CRC16 (`residue == 0xB001`), automatic 6-ones bit-stuffing, clean Hi-Z turnaround. Handles `SETUP → DATA0 → ACK(0xD2)` and `IN → DATA1(0x4B)` transmitting a **full 8-byte USB HID Boot Keyboard Report** (`[0x00, 0x00, Keycode, 0, 0, 0, 0, 0]` + CRC16) as well as bit-stuffing stress payloads (`0xFF`, `stuffed=2`). |
| **Protocol-Aware MitM & Cycle-Exact Fault Injection** *(Novel Use Case)* | Lane 0 (UART RX) + Lane 1 (Injector) + Lane 3 (SPI) | 8 + 10 + 16 inst | Lane 0 decodes incoming UART frames and fires `EVTOUT 1` on match; Lane 1 transparently passes a victim signal until the exact trigger cycle, then injects a deterministic low glitch while counting faults—while Lane 3 concurrently runs full-duplex SPI! |
| **WS2812B ("NeoPixel") Single-Wire Asymmetric Pulse-Width LED** | 1 lane | 19 inst | Strict duty-cycle timing (`T0H = 5 cyc` / `T1H = 11 cyc`, 16 cyc/bit exact)—impossible on fixed UART/SPI/I2C blocks; universally proven in Lean 4 (`ws2812b_pulse_width_exact`). |
| **Dallas 1-Wire (DS18B20) Single-Pin Bidirectional Master** | 1 lane | 38 inst | Reset pulse, slave Presence pulse detect (`EVTOUT 1`), 8-bit `SKIP ROM (0xCC)` write, and 8-bit slave scratchpad readback (`0x5B`) all on **one** open-drain bidirectional pad (`uio[0]`). |
| **Hardware Manchester Codec Loopback (IEEE 802.3)** | Lane 0 (TX) + Lane 1 (RX) | 34 + 8 inst | Exercises Plumb's shared hardware codec in **Manchester mode (`mode = 0x08`)**, emitting `(~~~b, b)` mid-bit transitions (`manchester_codec_two_step` proven in Lean 4). |
| **UART TX & RX (8N1)** | 1 lane each | 14 / 8 inst | `OUTBIT`/`INBIT` inline delays (exact 8 cyc/bit), `WAITPIN_FALL` edge sync, dynamic Pin Crossbar mirroring. |
| **Full-Duplex SPI Master (Mode 0)** | 1 lane | 16 inst | Simultaneous MSB-first `MOSI` shift-out and `MISO` capture (`HOST_TX` readback). |
| **Open-Drain I2C Master** | 1 lane | 30 inst | True open-drain signaling (`outPin=0`, driving `SDA`/`SCL` exclusively via `outOe`), `START`, 8-bit address/data, slave `ACK` sampling, `STOP`. |
| **4-Lane Simultaneous Concurrency & All-Concrete Execution** | All 4 lanes | 14–31 inst/lane | All 4 lanes running **UART + WS2812B + Open-Drain I2C + Full-Duplex SPI** simultaneously on the exact same clock cycles (both `.pasm` and capability-checked Concrete `.con`!). |

### Captured Logic-Analyzer Waveforms (Rendered Directly from Simulation)

![Plumb Low-Speed USB 1.1 Differential TX with Bit-Stuffing and CRC16](./waveforms/usb_ls_hid.svg)

![Plumb 4-Lane Simultaneous Multi-Protocol Execution](./waveforms/multilane_4proto.svg)

![Plumb Inter-Lane Event Crossbar MitM Fault Injection](./waveforms/mitm_fault_inject.svg)

---

## 4. The End-to-End Formal Verification Chain

Plumb verifies every layer of the stack with **zero `sorry` / zero `sorryAx`** (audited mechanically by Lean 4's kernel via `Plumb.Proofs.AxiomAudit`):

1. **26 Machine-Checked Lean 4 Theorems (`lean/Plumb/Proofs/`):**
   - **Full-Chip HDL Compiler & Structural Soundness:**
     - `LambdaHDL.Proofs.eval_opt` — proves `LambdaHDL`'s algebraic/peephole AST optimizer preserves exact semantics unconditionally for all expressions.
     - `plumbDesign_wf` — proves by pure kernel `rfl` that `LambdaHDL.Check.checkDesign plumbDesign = .ok ()` (zero combinational loops, zero undefined/ill-typed signals, exact port ABI across `PlumbCore` + all 4 submodules).
   - **Firmware → Wire Waveforms (Universal over `∀ b : BitVec 8`):**
     - `uartTx_waveform_exact` — proves exact START, all 8 LSB-first data bits at exact 4-cycle spacing, and STOP for all 256 bytes.
     - `uartRx_waveform_exact` — proves falling-edge capture and exact recovery of all 256 bytes into `hostTx`.
     - `spiMaster_waveform_exact` — proves exact MSB-first `MOSI`, rising `SCLK`, and `CS_n` framing for all 256 bytes.
     - `i2cMaster_waveform_exact` — proves open-drain safety (`outPin == 0`), `START`, all 8 inverted `SDA_oe` bits while `SCL` is released high, and `STOP` for all 256 bytes.
     - `ws2812b_pulse_width_exact` — proves exact asymmetric pulse-width duty-cycle encoding for all 256 color bytes.
     - `mitm_event_trigger_exact` — proves deterministic next-cycle cross-lane fault injection via `eventXbar`.
   - **Full-Chip System Safety (`SystemProofs.lean`):**
     - `chipOutputs_cfgMode_hiz`, `stepChip_reset_safe`, `stepChip_runMode_imem_xbar_immutable`, `stepChip_disabled_lanes_isolated` (all 4 lanes!).
   - **Hardware Codec Math:**
     - `usb_crc16_universal_residue` — proves that for **all 65,536** 16-bit remainders, appending `~crc` LSB-first through `poly = 0xA001` yields the USB 1.1 magic residue `0xB001`.
     - `usb_crc5_zero_token`, `nrzi_decode_encode`, `usb_bitstuff_after_six_ones`, `manchester_codec_two_step`.
   - **LambdaHDL RTL ≡ Lean ISA Spec (`∀ t : Nat`):**
     - `laneStepExpr_eq_spec` (all 16 opcodes), `plumbLaneMod_eq_spec` (sequential `stepModule` induction), `delay_preserves_state`.
     - `codecStepExpr_eq_spec`, `plumbCodecMod_eq_spec` (sequential `stepModule` induction).
     - `route16Expr_eq_spec`, `route16_identity`, `setSel64_readback`, `eventXbarExpr_eq_spec`.
2. **Verified Assembler Cross-Check (`scripts/verify_asm_match.py`):**
   Mechanically confirms `firmware/plumb_asm.py` emits bit-identical 16-bit words to the Lean ROMs proven in `FirmwareProofs.lean` and checks all 13 shipped `.pasm` programs fit within 64 instructions.
3. **Yosys SAT Equivalence (`test/run_yosys_checks.sh`, 6 SAT proofs):**
   Proves combinational and sequential temporal-induction equivalence from raw LambdaHDL `rtl/gen/plumb_design.sv` → lint-clean Tiny Tapeout `src/*.sv` → Yosys synthesized gate netlists.
4. **SymbiYosys Unbounded IC3/PDR (`test/plumb_formal.sby`, `abc pdr`):**
   Proves all 15 chip-level safety assertions unboundedly (`∀ t ≥ 0`, `2.36s`, `DONE (PASS, rc=0)`): `cfg_mode ⇒ uio_oe == 0`, deterministic reset to identity crossbars (`0xFEDCBA9876543210`) & disabled lanes, **IMEM & crossbar immutability during run mode**, and **disabled-lane state isolation across all 4 lanes (`lane0_st..lane3_st`)**.
5. **167,500+ Cycles of Bit-Exact Lean 4 Lockstep Verification (0 Divergent Bits):**
   - **14/14 cocotb protocol & concurrency tests (67,437 cycles each)** running across Verilator RTL, Icarus Verilog (`-g2012` + `tb.fst`), AND Yosys post-synthesis gate-level simulation with `--x-initial unique` randomized ASIC flip-flop power-up.
   - **100,066-cycle C++ Verilator vs Lean 4 Differential Fuzzer (`test/fuzz_100k.cpp`):** achieves **100% functional ISA coverage** across all 16 opcodes, 16 ALU sub-ops, 10 Codec commands, 4 `WAITPIN`, 4 `JMP`, 3 `WAITEVT`, 4 `HOST_IO`, and 7 SPI Loader commands with **zero divergent bits**.

---

## 5. Software & Developer Experience

- **Assembler (`firmware/plumb_asm.py`):** Supports labels, `.equ` constants, clean mnemonics for all 16 opcodes, and emits hex, JSON, or 32-bit SPI loader frames.
- **RP2350 Demo Board Loader (`firmware/rp2350_loader.py`):** MicroPython/Python driver targeting the Tiny Tapeout RP2350 host to reset Plumb, load lane IMEMs, configure pin crossbars, push `HOST_RX` bytes, and read back `HOST_TX` telemetry.
- **Interactive CLI Simulator & Disassembler (`firmware/plumb_sim.py`):** Compiles/assembles any `.pasm` or Concrete `.con` program, disassembles IMEM words, executes it on the Lean 4 golden model, and prints an instant ASCII logic-analyzer waveform in the terminal.
- **Concrete → Plumb Prototype Compiler (`firmware/concrete/`):** Compiles capability-checked Concrete protocol code (`with(Pins, Timing, HostIO)`) with `#[requires]`/`#[ensures]`/`#[cycle_budget]` annotations directly to Plumb machine code across **4 protocols** (`uart_tx.con`, `spi_master.con`, `i2c_master.con`, `ws2812_tx.con`), rejecting undeclared hardware access at compile time.

---

## 6. Silicon Area, FPGA Validation & Bring-Up Plan

- **Lint & Tiny Tapeout Readiness:** `src/*.sv` passes `verilator --lint-only -Wall` with **0 warnings, 0 errors** and `iverilog -g2012` cleanly; configured for Tiny Tapeout IHP CMOS5L (`8×4` tiles, `src/config.json`, `info.yaml`, `docs/info.md`, `.github/workflows/{gds,test,docs}.yaml`).
- **Synthesis Footprint:** Full 4-lane `tt_um_plumb` (`PlumbCore` + 4×`PlumbLaneStep` + `PlumbCodecStep` + 3×`PlumbPinXbar` + `PlumbEventXbar`) synthesizes to **30,413** generic Yosys primitive cells (**4,663 FFs**), mapping to ~15K–18K IHP `sg13g2` standard cells (~50–60% utilization of the ~32K-cell `8×4` tile budget, with comfortable routing headroom).
- **FPGA Place & Route (ULX3S 85F, Lattice ECP5):** Places and routes via open-source `yosys synth_ecp5` + `nextpnr-ecp5` using **13% LUT4s** (`11,644 / 83,640`) and **5% DFFs** (`4,654 / 83,640`), closing timing at **51.17 MHz** (over 2× the 25 MHz board clock, with onboard `US2` 1.5 kΩ `D-` pull-up wired for Low-Speed USB hardware demos).
- **Next Hardware Milestone:** Once the ULX3S 85F boards, RP2350 Pico 2 hosts, and DSLogic Plus 400 MHz logic analyzer arrive in Buenos Aires, we will run the exact same `usb_ls_rx.pasm` + `usb_ls_tx.pasm` firmware on live silicon against a Linux PC (`lsusb` + HID keystroke capture) and capture real oscilloscope/logic-analyzer traces alongside IHP CMOS5L LibreLane GDS/STA sign-off.

---

## 7. AI-Assisted Design & Verification Disclosure

In the spirit of Jane Street's request for transparency on AI-assisted hardware design:

- **Where AI assisted:** Architecture iteration, LambdaHDL RTL authoring, Lean 4 proof tactic engineering, assembly firmware prototyping, cocotb testbench authoring, and documentation drafting were developed collaboratively with AI coding assistants (Antigravity / LLM agents).
- **Why verification is the centerpiece:** Zero lines of RTL, firmware, or documentation are trusted on faith. Every core datapath claim is checked by independent, non-AI authorities: the **Lean 4 kernel** (26 theorems, zero `sorryAx`), **Yosys SAT / ABC**, **SymbiYosys IC3/PDR (`abc pdr`)**, **Verilator + Icarus Verilog**, **independent Python protocol decoders / Virtual USB 1.1 Host**, and **`nextpnr-ecp5`** FPGA timing closure. Whenever a subtle bug appeared (such as unreset `combLUT` IMEMs producing `X` under 4-state Icarus random-jump fuzzing, or `HExpr.bvCat` associativity vs `BitVec.append`), the formal tools and lockstep harness caught it immediately and mechanically.
