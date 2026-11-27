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

- **Upward (Certified Assembler & Firmware → Wire Waveforms):** Our certified Lean 4 assembler (`Plumb.Asm`) proves a total bijection across all **65,536** 16-bit machine words (`0` illegal opcodes), while actual Plumb firmware programs produce mathematically exact UART TX, UART RX, SPI Mode-0, Open-Drain I2C, WS2812B, and MitM waveforms across **all 256 possible payload bytes (`∀ b : BitVec 8`)**.
- **Downward (ISA → LambdaHDL RTL → IHP 130nm Standard Cells):** Every LambdaHDL hardware module (`PlumbLaneStep`/`PlumbLane`, 32-bit CRC-32 `PlumbCodecStep`/`PlumbCodec`, `PlumbPinXbar`, `PlumbEventXbar`, and the full 4-lane `PlumbCore`) is statically verified acyclic & well-typed (`plumbDesign_wf`), proven safe directly on `PlumbCore`'s guarded rules & `HAssert` (`plumbCore_init_safe`, `plumbCore_hassert_always_holds`, `plumbCore_cfgMode_hiz`, `plumbCore_runMode_cfg_immutable`), proven cycle-exact through `LambdaHDL`'s AST optimizer (`eval_opt`) and mathematical induction over **`∀ t : Nat`**, then proven **SAT-equivalent** through Yosys sanitization and gate synthesis, mapped directly to **IHP 130nm CMOS5L (`ihp-sg13cmos5l`)** standard cells (`37.6%` of `8×4` area, `+7.74 ns` slow-corner slack @ 50 MHz), and finally verified by **SymbiYosys IC3/PDR unbounded safety proofs (`1.77s`)** and **212,000+ cycles** of bit-exact Lean 4 lockstep simulation across Verilator, Icarus `-g2012`, randomized-FF gate netlists, a 100k-cycle C++ differential fuzzer, and our zero-install **Plumb Studio** browser playground.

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
4. **Shared 32-Bit CRC / LFSR / Line-Codec Engine:**
   Bit-banging Ethernet CRC-32, USB CRC-16, NRZI, Manchester, and 6-ones bit-stuffing purely in software burns instructions and introduces timing jitter. Plumb's shared 80-bit codec engine executes arbitrary up-to-32-bit reflected CRC/LFSR steps (`poly = 0xEDB88320` for IEEE 802.3 Ethernet CRC-32 via 1-cycle `CODEC_RESET_32`, `0xA001` for USB CRC-16, `0x0014` for USB CRC-5), NRZI encode/decode, automatic 6-ones bit-stuff detection (`stuffReq`), `STUFF_BIT` (toggles NRZI without touching CRC!), and single-step-CRC IEEE 802.3 Manchester encoding in **1 clock cycle**.
5. **Inter-Lane Event Crossbar:**
   A 4-channel combinational OR event bus lets one lane wake or trigger another lane on the exact next clock cycle (`EVTOUT` → `WAITEVT`/`READEVT`). This enables protocol bridges, half-duplex RX/TX coordination, and **cycle-exact hardware Man-in-the-Middle (MitM) fault injection**—a use case beyond standard serial bridges.
6. **ASIC-Safe Power-Up & Host Reloading:**
   Because ASIC flip-flops do not power up at zero and deselected Tiny Tapeout projects lose state, every register resets cleanly from `rst_n` (verified under Verilator `--x-initial unique` randomized FF power-up), and `cfg_mode` (`ui_in[7]=1`) forces `uio_oe == 8'h00` unconditionally while the RP2350 host streams programs over SPI.

---

## 3. Protocols & Headline Demos

All protocols below run as **reprogrammable software** loaded over SPI after reset—no fixed UART, SPI, I2C, or USB hardware blocks exist on the chip:

| Protocol / Demo | Lanes Used | IMEM Size | Key Hardware Features Exercised |
| --- | --- | --: | --- |
| **10BASE-T Ethernet II + IPv4 + UDP (`"PLUMB!"`)** *(Jane Street Stretch Goal #2)* | All 4 lanes (`S0` + `S1` + `TX` + `FCS`) | 63 + 64 + 57 + 55 inst | **Zero-suppressed 4-bit Event Crossbar streaming** (`200 cyc/nibble`), exact `T_HALF = 25` cyc/half-bit (`50 MHz / 50 = 10.000 Mbps`), live hardware **IEEE 802.3 CRC-32** FCS (`0xA85461C6`, magic residue `0xDEBB20E3`), valid IPv4 (`0x66C8`) & UDP (`0xE414`) checksums, seamless tri-state Lane 2 (`uio[1:0]`) → Lane 3 (`uio[5:4]`) handoff with **0 cycles bus contention**, `TP_IDL`, and downloadable real Wireshark capture ([`plumb_10baset_udp.pcap`](./captures/plumb_10baset_udp.pcap)). |
| **Low-Speed USB 1.1 Full 8-Byte HID Boot Keyboard Report** *(Jane Street Stretch Goal #1)* | Lane 2 (RX) + Lane 3 (TX) | 37 + 64 inst | Differential `D+/D-` on `uio[1:0]`, Pin Crossbar bus sharing, Event Crossbar half-duplex handoff, hardware NRZI decode/encode, reflected USB CRC-16 (`residue == 0xB001`), automatic 6-ones bit-stuffing, clean Hi-Z turnaround. Handles `SETUP → DATA0 → ACK(0xD2)` and `IN → DATA1(0x4B)` transmitting a **full 8-byte USB HID Boot Keyboard Report** (`[0x00, 0x00, Keycode, 0, 0, 0, 0, 0]` + CRC-16) as well as bit-stuffing stress payloads (`0xFF`, `stuffed=2`). |
| **Protocol-Aware MitM & Cycle-Exact Fault Injection** *(Novel Use Case)* | Lane 0 (UART RX) + Lane 1 (Injector) + Lane 3 (SPI) | 8 + 10 + 16 inst | Lane 0 decodes incoming UART frames and fires `EVTOUT 1` on match; Lane 1 transparently passes a victim signal until the exact trigger cycle, then injects a deterministic low glitch while counting faults—while Lane 3 concurrently runs full-duplex SPI! |
| **WS2812B ("NeoPixel") Single-Wire Asymmetric Pulse-Width LED** | 1 lane | 19 inst | Strict duty-cycle timing (`T0H = 5 cyc` / `T1H = 11 cyc`, 16 cyc/bit exact)—impossible on fixed UART/SPI/I2C blocks; universally proven in Lean 4 (`ws2812b_pulse_width_exact`). |
| **Dallas 1-Wire (DS18B20) Single-Pin Bidirectional Master** | 1 lane | 38 inst | Reset pulse, slave Presence pulse detect (`EVTOUT 1`), 8-bit `SKIP ROM (0xCC)` write, and 8-bit slave scratchpad readback (`0x5B`) all on **one** open-drain bidirectional pad (`uio[0]`). |
| **Hardware Manchester Codec Loopback (IEEE 802.3)** | Lane 0 (TX) + Lane 1 (RX) | 34 + 8 inst | Exercises Plumb's shared hardware codec in **Manchester mode (`mode = 0x08`)**, emitting `(~~~b, b)` mid-bit transitions (`manchester_codec_two_step` proven in Lean 4). |
| **UART TX & RX (8N1)** | 1 lane each | 14 / 8 inst | `OUTBIT`/`INBIT` inline delays (exact 8 cyc/bit), `WAITPIN_FALL` edge sync, dynamic Pin Crossbar mirroring. |
| **Full-Duplex SPI Master (Mode 0)** | 1 lane | 16 inst | Simultaneous MSB-first `MOSI` shift-out and `MISO` capture (`HOST_TX` readback). |
| **Open-Drain I2C Master** | 1 lane | 30 inst | True open-drain signaling (`outPin=0`, driving `SDA`/`SCL` exclusively via `outOe`), `START`, 8-bit address/data, slave `ACK` sampling, `STOP`. |
| **4-Lane Simultaneous Concurrency & All-Concrete Execution** | All 4 lanes | 14–31 inst/lane | All 4 lanes running **UART + WS2812B + Open-Drain I2C + Full-Duplex SPI** simultaneously on the exact same clock cycles (both `.pasm` and capability-checked Concrete `.con`!). |

### Captured Logic-Analyzer Waveforms (Rendered Directly from Simulation)

![Plumb 4-Lane 10BASE-T Ethernet II + IPv4 + UDP with Live Hardware IEEE 802.3 CRC-32](./waveforms/eth_10baset_udp.svg)

![Plumb Low-Speed USB 1.1 Differential TX with Bit-Stuffing and CRC16](./waveforms/usb_ls_hid.svg)

![Plumb 4-Lane Simultaneous Multi-Protocol Execution](./waveforms/multilane_4proto.svg)

![Plumb Inter-Lane Event Crossbar MitM Fault Injection](./waveforms/mitm_fault_inject.svg)

---

## 4. The End-to-End Formal Verification Chain

Plumb verifies every layer of the stack with **zero `sorry` / zero `sorryAx`** (audited mechanically by Lean 4's kernel via `Plumb.Proofs.AxiomAudit`):

1. **34 Machine-Checked Lean 4 Theorems (`lean/Plumb/Proofs/` & `lean/Plumb/Asm.lean`):**
   - **Full-Chip HDL Compiler, Structural & Direct `PlumbCore` Hardware Safety:**
     - `LambdaHDL.Proofs.eval_opt` — proves `LambdaHDL`'s algebraic/peephole AST optimizer preserves exact semantics unconditionally for all expressions.
     - `plumbDesign_wf` — proves by pure kernel `rfl` that `LambdaHDL.Check.checkDesign plumbDesign = .ok ()` (zero combinational loops, zero undefined/ill-typed signals, exact port ABI across `PlumbCore` + all 4 submodules).
     - `plumbCore_init_safe`, `plumbCore_hassert_always_holds`, `plumbCore_cfgMode_hiz`, `plumbCore_runMode_cfg_immutable` — prove reset initialization, mathematical unreachability of `PlumbCore`'s embedded `$fatal` `HAssert`, config-mode Hi-Z, and 10-rule `HRule` run-mode configuration immutability directly on the `LambdaHDL` `HModule` that generates `src/PlumbCore.sv`.
   - **Certified 65,536-Word ISA Bijection (`Plumb.Asm`):**
     - `asm_decode_encode` & `asm_encode_decode` — prove a total bijection between strongly-typed `Instr` AST and all 65,536 `BitVec 16` machine words (zero illegal encodings, zero opcode aliasing).
   - **Firmware → Wire Waveforms (Universal over `∀ b : BitVec 8`):**
     - `uartTx_waveform_exact`, `uartRx_waveform_exact`, `spiMaster_waveform_exact`, `i2cMaster_waveform_exact`, `ws2812b_pulse_width_exact`, `mitm_event_trigger_exact`.
   - **Full-Chip Spec System Safety (`SystemProofs.lean`):**
     - `chipOutputs_cfgMode_hiz`, `stepChip_reset_safe`, `stepChip_runMode_imem_xbar_immutable`, `stepChip_disabled_lanes_isolated` (all 4 lanes!).
   - **Hardware Codec Math (Universal over $2^{16}$ and $2^{32}$):**
     - `eth_crc32_universal_residue` — proves that for **all $2^{32}$** 32-bit remainders, appending `~crc` LSB-first through `poly = 0xEDB88320` yields the IEEE 802.3 Ethernet magic residue **`0xDEBB20E3`**.
     - `manchester_crc32_single_step` — proves two Manchester `CODEC_FEED` calls advance CRC-32 **exactly once** per bit.
     - `usb_crc16_universal_residue` — proves that for **all 65,536** 16-bit remainders, appending `~crc` LSB-first through `poly = 0xA001` yields the USB 1.1 magic residue **`0xB001`**.
     - `usb_crc5_zero_token`, `nrzi_decode_encode`, `usb_bitstuff_after_six_ones`, `manchester_codec_two_step`.
   - **LambdaHDL RTL ≡ Lean ISA Spec (`∀ t : Nat`):**
     - `laneStepExpr_eq_spec` (all 16 opcodes), `plumbLaneMod_eq_spec` (sequential `stepModule` induction), `delay_preserves_state`.
     - `codecStepExpr_eq_spec`, `plumbCodecMod_eq_spec` (sequential `stepModule` induction).
     - `route16Expr_eq_spec`, `route16_identity`, `setSel64_readback`, `eventXbarExpr_eq_spec`.
2. **Verified Assembler Cross-Check (`scripts/verify_asm_match.py`):**
   Mechanically confirms `firmware/plumb_asm.py` emits bit-identical 16-bit words to the Lean ROMs proven in `FirmwareProofs.lean` and checks all **17** shipped `.pasm` programs fit within 64 instructions.
3. **Yosys SAT Equivalence (`test/run_yosys_checks.sh`, 6 SAT proofs):**
   Proves combinational and sequential temporal-induction equivalence from raw LambdaHDL `rtl/gen/plumb_design.sv` → lint-clean Tiny Tapeout `src/*.sv` → Yosys synthesized gate netlists.
4. **SymbiYosys Unbounded IC3/PDR (`test/plumb_formal.sby`, `abc pdr`):**
   Proves all 15 chip-level safety assertions unboundedly (`∀ t ≥ 0`, **`1.77s`**, `DONE (PASS, rc=0)`): `cfg_mode ⇒ uio_oe == 0`, deterministic reset to identity crossbars (`0xFEDCBA9876543210`) & disabled lanes, **IMEM & crossbar immutability during run mode**, and **disabled-lane state isolation across all 4 lanes (`lane0_st..lane3_st`)**.
5. **212,000+ Cycles of Bit-Exact Lean 4 Lockstep Verification (0 Divergent Bits):**
   - **15/15 cocotb protocol & concurrency tests (112,000 cycles each)** running across Verilator RTL, Icarus Verilog (`-g2012` + `tb.fst`), AND Yosys post-synthesis gate-level simulation with `--x-initial unique` randomized ASIC flip-flop power-up — including BOTH **Low-Speed USB 1.1** and **10BASE-T Ethernet UDP**.
   - **100,074-cycle C++ Verilator vs Lean 4 Differential Fuzzer (`test/fuzz_100k.cpp`):** achieves **100% functional ISA coverage** across all 16 opcodes, 16 ALU sub-ops, **15/15 Codec commands**, 4 `WAITPIN`, 4 `JMP`, 3 `WAITEVT`, 4 `HOST_IO`, and 7 SPI Loader commands with **zero divergent bits**.

---

## 5. Software & Developer Experience

- **Plumb Studio Zero-Install Browser Playground ([`docs/playground/index.html`](./playground/index.html)):** Single-file HTML/JS IDE with live 4-lane `.pasm` editing, 6 one-click flagship demos (10BASE-T Ethernet + live Wireshark `.pcap` download, Low-Speed USB 1.1 HID, MitM Fault Injection, 4-Lane Kitchen Sink, WS2812B, Dallas 1-Wire), pan/zoom oscilloscope canvas, register & 80-bit CRC-32 codec inspector — cross-verified **bit-exact** against Lean 4 `plumb-golden` across **56,067 cycles** (`make verify-playground`).
- **Assembler (`firmware/plumb_asm.py`):** Supports labels, `.equ` constants, clean mnemonics for all 16 opcodes & 15 codec commands, and emits hex, JSON, or 32-bit SPI loader frames.
- **RP2350 Demo Board Loader (`firmware/rp2350_loader.py`):** MicroPython/Python driver targeting the Tiny Tapeout RP2350 host to reset Plumb, load lane IMEMs, configure pin crossbars, push `HOST_RX` bytes, and read back `HOST_TX` telemetry.
- **Interactive CLI Simulator & Disassembler (`firmware/plumb_sim.py`):** Compiles/assembles any `.pasm` or Concrete `.con` program, disassembles IMEM words (including all 15 `CODEC_*` sub-ops), executes it on the Lean 4 golden model, and prints an instant ASCII logic-analyzer waveform in the terminal.
- **Concrete → Plumb Prototype Compiler (`firmware/concrete/`):** Compiles capability-checked Concrete protocol code (`with(Pins, Timing, HostIO)`) with `#[requires]`/`#[ensures]`/`#[cycle_budget]` annotations directly to Plumb machine code across **4 protocols** (`uart_tx.con`, `spi_master.con`, `i2c_master.con`, `ws2812_tx.con`), rejecting undeclared hardware access at compile time.

---

## 6. Real IHP 130nm CMOS5L Silicon Area/STA, FPGA Validation & Bring-Up Plan

- **Lint & Tiny Tapeout Readiness:** `src/*.sv` passes `verilator --lint-only -Wall` with **0 warnings, 0 errors** and `iverilog -g2012` cleanly; configured for Tiny Tapeout IHP CMOS5L (`8×4` tiles, `src/config.json`, `info.yaml`, `docs/info.md`, `.github/workflows/{gds,test,docs}.yaml`).
- **Real IHP 130nm CMOS5L (`ihp-sg13cmos5l`) Standard-Cell Synthesis & Dual-Corner STA (`make synth-ihp`):**
  - **Typical (`1.20 V, 25 °C`):** **`32,160`** stdcells (`4,687` `sg13cmos5l_dfrbpq_1` FFs + `27,473` comb), **`460,411.3 µm²` (`0.460 mm²`, `37.6%` of Tiny Tapeout's `1,724.16 × 710.64 µm` = `1.225 mm²` `8×4` area)**, **`7.86 ns`** worst-case combinational delay (**`+12.14 ns` setup slack @ 50 MHz**, **`127.2 MHz`** pre-layout Fmax).
  - **Worst-Case Slow (`1.08 V, 125 °C`):** **`32,096`** stdcells, **`460,003.2 µm²` (`37.5%` of `8×4`)**, **`12.26 ns`** worst-case delay (**`+7.74 ns` setup slack @ 50 MHz**, **`81.6 MHz`** pre-layout Fmax).
  - Leaves **>62% area headroom** for clock tree synthesis, hold buffers, decoupling caps, and congestion-free 5-metal routing well under LibreLane's `PL_TARGET_DENSITY_PCT: 65`.
- **FPGA Place & Route (ULX3S 85F, Lattice ECP5):** Places and routes via open-source `yosys synth_ecp5` + `nextpnr-ecp5` using **13% LUT4s** (`11,570 / 83,640`) and **5% DFFs** (`4,687 / 83,640`), closing timing at **`46.26 MHz`** (nearly 2× the 25 MHz board clock, with onboard `US2` 1.5 kΩ `D-` pull-up wired for Low-Speed USB hardware demos).
- **Next Hardware Milestone:** Once the ULX3S 85F boards, RP2350 Pico 2 hosts, and DSLogic Plus 400 MHz logic analyzer arrive in Buenos Aires, we will run the exact same `usb_ls_rx.pasm` + `usb_ls_hid8_tx.pasm` and `eth_10baset_*.pasm` firmware on live silicon against a Linux PC (`lsusb` + HID keystroke capture + live Wireshark packet reception) and capture real oscilloscope/logic-analyzer traces alongside full LibreLane GDS/LVS/DRC sign-off.

---

## 7. AI-Assisted Design & Verification Disclosure

In the spirit of Jane Street's request for transparency on AI-assisted hardware design:

- **Where AI assisted:** Architecture iteration, LambdaHDL RTL authoring, Lean 4 proof tactic engineering, assembly firmware prototyping, cocotb testbench authoring, Plumb Studio browser playground, and documentation drafting were developed collaboratively with AI coding assistants (Antigravity / LLM agents).
- **Why verification is the centerpiece:** Zero lines of RTL, firmware, or documentation are trusted on faith. Every core datapath claim is checked by independent, non-AI authorities: the **Lean 4 kernel** (**34 theorems**, zero `sorryAx`), **Yosys SAT / ABC** (mapped directly to **IHP 130nm CMOS5L** standard cells), **SymbiYosys IC3/PDR (`abc pdr`)**, **Verilator + Icarus Verilog**, **independent Python protocol decoders / Virtual USB 1.1 Host / IEEE 802.3 Ethernet `.pcap` CRC-32 verifier**, and **`nextpnr-ecp5`** FPGA timing closure. Whenever a subtle bug appeared (such as unreset `combLUT` IMEMs producing `X` under 4-state Icarus random-jump fuzzing, 1-cycle Manchester FCS phase drift, or `HExpr.bvCat` associativity vs `BitVec.append`), the formal tools and lockstep harness caught it immediately and mechanically.
