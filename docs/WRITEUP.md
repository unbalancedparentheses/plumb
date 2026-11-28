# Plumb: A Formally Verified, Cycle-Exact 4-Lane Protocol Emulator ASIC

> *Jane Street Protocol Emulator ASIC Competition — Technical Write-Up (v1.0 — Tapeout-Ready)*  
> **Target Process:** IHP 130nm CMOS5L (`ihp-sg13cmos5l`) via Tiny Tapeout (`8×4` tiles, `1.225 mm²`, 24 digital I/Os)  
> **Team:** LambdaClass & collaborators, Buenos Aires, Argentina  
> **Interactive Demo:** [Plumb Studio](https://unbalancedparentheses.github.io/plumb/) (`docs/playground/index.html`) · **Silicon Sign-Off:** [`docs/layout/`](./layout/) (`0` DRC, `0` LVS, `10/10` Precheck, `18/18` `GL_TEST`)

---

## 1. Thesis: Generating Designs Got Cheap; Verifying Them Did Not

A general-purpose protocol emulator faces two opposing pressures:

1. **Flexibility:** Fixed UART, SPI, and I2C peripherals cannot adapt after tapeout when a user invents a new wire protocol, changes framing, or needs cycle-accurate fault injection.
2. **Trust:** Programmable silicon is notoriously easy to get subtly wrong—off-by-one shift edges, bit-stuffing drift across CRC boundaries, crossbar glitches during host loading, or flip-flops powering up non-zero on real ASIC silicon.

**Plumb** resolves both with a single design decision: **design the ISA and microarchitecture specifically for machine-checked proof in Lean 4**, and generate the entire synthesizable 4-lane chip hierarchy directly from the same Lean 4 codebase via **LambdaHDL** (emitting both SystemVerilog and FIRRTL 4.0).

Instead of writing Verilog first and bolting on tests later, Plumb's **Lean 4 executable ISA specification** is the single source of truth from which we prove:

- **Upward (Certified Concrete Compiler & Bijective Assembler → Wire Waveforms):** Our certified Lean 4 Concrete compiler (`Plumb.Concrete`) statically rejects capability violations (`with(Pins, Timing, HostIO, Events, Codec)`) and compiles **all 4 Concrete protocols (`uartTx`, `spiMaster`, `i2cMaster`, `ws2812`)** bit-for-bit to proven ROMs, our certified assembler (`Plumb.Asm`) proves a total bijection across all **65,536** 16-bit machine words (`0` illegal opcodes), and actual Plumb firmware programs produce mathematically exact UART TX, UART RX, SPI Mode-0, Open-Drain I2C, WS2812B, and MitM waveforms across **all 256 possible payload bytes (`∀ b : BitVec 8`)**.
- **Downward (ISA → LambdaHDL RTL → Routed IHP 130nm CMOS5L Silicon):** Every LambdaHDL hardware module (`PlumbLaneStep`, 4× non-halting `PlumbRxFifo`, 32-bit CRC-32 `PlumbCodecStep`, `PlumbPinXbar`, `PlumbEventXbar`, and the full 4-lane `PlumbCore`) is statically verified acyclic & well-typed (`plumbDesign_wf`), proven safe & output-exact directly on `PlumbCore`, proven cycle-exact through `LambdaHDL`'s AST optimizer (`eval_opt`) and mathematical induction over **`∀ t : Nat`** (**50 machine-checked Lean 4 theorems, `0 sorryAx`**), proven **SAT-equivalent** (7/7 proofs), hardened into a **routed IHP 130nm CMOS5L (`ihp-sg13cmos5l`) GDS** (`51.954%` util, **`0` Magic DRC, `0` Netgen LVS, `0` antenna, `10/10` Tiny Tapeout Precheck, `+1.913 ns` slow / `+6.771 ns` typ post-layout setup slack @ 50 MHz, `17.80 mW`**), and verified across **18/18 power-aware post-layout `GL_TEST`** (`160,523` cycles), **SymbiYosys IC3/PDR** (`21/21` assertions in `2.23s`), a **100,668-cycle** C++ differential fuzzer (100% ISA coverage), and **Plumb Studio** (`98,283` cycles).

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
6. **Non-Halting 4-Deep Streaming Host FIFOs & ASIC-Safe Power-Up:**
   Because ASIC flip-flops do not power up at zero and deselected Tiny Tapeout projects lose state, every register resets cleanly from `rst_n` (verified under Verilator `--x-initial unique` randomized FF power-up and `18/18` power-aware IHP `GL_TEST`), and `cfg_mode` (`ui_in[7]=1`) forces `uio_oe == 8'h00` unconditionally. Once enabled via SPI command `0x8` (`stream_en = 1`), the RP2350 host can stream arbitrary dynamic payloads (`0x5`) directly into each lane's 4-deep circular `PlumbRxFifo` while `cfg_mode = 0` and all 4 lanes run uninterrupted at 50 MHz with zero jitter.

### How Plumb Compares to Existing Approaches

| Capability | Fixed Peripherals (UART/SPI/I2C) | Soft-Core MCU (e.g. RV32I) | RP2040 / RP2350 PIO | **Plumb ASIC (`tt_um_plumb`)** |
| :--- | :---: | :---: | :---: | :---: |
| **Post-tapeout new protocols** | No | Software bit-bang (jittery) | Yes (32 inst shared) | **Yes (`4 × 64` private IMEMs)** |
| **1-cycle deterministic timing** | Fixed | No (branches/bus stalls) | Yes | **Yes (mathematically proven)** |
| **Hardware CRC-32 / CRC-16 / NRZI / Bit-Stuff / Manchester** | Fixed per block | Software (too slow @ 10 Mbps) | No (must bit-bang) | **Yes (shared 80-bit 1-cycle codec)** |
| **Dynamic Pin Crossbar (any lane ↔ any pin)** | Fixed pinmux | Fixed GPIO | Contiguous pin windows | **Full 16×16 In/Out/OE crossbar** |
| **1-cycle Inter-Lane MitM & Event Crossbar** | No | No (ISR latency) | 8 IRQ flags | **4-ch combinational Event Xbar** |
| **Non-halting live host streaming** | Per-block DMA | Bus contention | 4-deep TX/RX FIFOs | **4× 4-deep `PlumbRxFifo` (`stream_en`)** |
| **Machine-checked Lean 4 → Silicon proof chain** | No | No | No | **50 Lean theorems (`0 sorryAx`) + SAT + PDR** |

---

## 3. Protocols & Headline Demos

All protocols below run as **reprogrammable software** loaded over SPI after reset—no fixed UART, SPI, I2C, or USB hardware blocks exist on the chip:

| Protocol / Demo | Lanes Used | IMEM Size | Key Hardware Features Exercised |
| --- | --- | --: | --- |
| **Dynamic Live-Streaming 10BASE-T Ethernet NIC (`"JANE STREET!"`)** *(Jane Street Stretch Goal #2)* | Lane 2 (TX) + Lane 3 (FCS) | 52 + 49 inst | **Non-halting 4-deep streaming Host FIFO (`stream_en=1`):** streams arbitrary dynamic Ethernet II + IPv4 + UDP payloads live over SPI with **0 bytes hardcoded in IMEM**, 0 pauses, exact `10.000 Mbps`, live hardware **IEEE 802.3 CRC-32** (`0xDEBB20E3`), leaving Lanes 0 & 1 completely free! (Plus standalone 4-lane `"PLUMB!"` demo & [`plumb_10baset_udp.pcap`](./captures/plumb_10baset_udp.pcap).) |
| **10BASE-T Manchester RX + HW CRC-32 → Event Xbar Bridge** | Lane 0 (RX) + Lane 1 (Bridge) | 44 + 10 inst | Decodes live 10BASE-T Manchester frames, validates all 4 bytes of hardware IEEE 802.3 CRC-32 against `0xDEBB20E3`, publishes decoded payload, and triggers peer Lane 1 via Event Crossbar! |
| **ISO 11898 CAN 2.0A / 2.0B Open-Drain Bit-Stuffing Transceiver** | 1 lane | 62 inst | True open-drain dominant/recessive (`uio[0]`), exact 20 cyc/bit, automatic 5-bit bit-stuffing on BOTH `11111→0` and `00000→1`, live FIFO streaming, verified against ISO 11898 CRC-15 (`0x4599`). |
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

![Plumb Non-Halting Live-Streaming 10BASE-T Ethernet NIC ("JANE STREET!" UDP)](./waveforms/eth_10baset_stream.svg)
*(Downloadable Wireshark capture: [`plumb_10baset_stream_janestreet.pcap`](./captures/plumb_10baset_stream_janestreet.pcap) — 64B Ethernet II + IPv4 + UDP `"JANE STREET!"`, IEEE 802.3 CRC-32 residue `0xDEBB20E3`.)*

![Plumb ISO 11898 CAN 2.0A Open-Drain Frame with 5-Bit Bit-Stuffing & CRC-15](./waveforms/can_20_tx.svg)

![Plumb 4-Lane 10BASE-T Ethernet II + IPv4 + UDP with Live Hardware IEEE 802.3 CRC-32](./waveforms/eth_10baset_udp.svg)

![Plumb Low-Speed USB 1.1 Differential TX with Bit-Stuffing and CRC16](./waveforms/usb_ls_hid.svg)

![Plumb 4-Lane Simultaneous Multi-Protocol Execution](./waveforms/multilane_4proto.svg)

![Plumb Inter-Lane Event Crossbar MitM Fault Injection](./waveforms/mitm_fault_inject.svg)

---

## 4. The End-to-End Formal Verification Chain

Plumb verifies every layer of the stack with **zero `sorry` / zero `sorryAx`** (audited mechanically by Lean 4's kernel via `Plumb.Proofs.AxiomAudit`):

1. **50 Machine-Checked Lean 4 Theorems (`lean/Plumb/Proofs/`, `lean/Plumb/Asm.lean`, `lean/Plumb/Concrete.lean`):**
   - **Certified Concrete → Plumb Compiler (`Plumb.Concrete`, 11 theorems):** `concrete_cap_sound`, `concrete_fits_imem`, `concrete_rejects_missing_pins`, plus certified compilation AND bit-exact ROM equivalence (`∀ b : BitVec 8`) for **ALL 4 Concrete protocols**: `uartTxCon`, `spiMasterCon`, `i2cMasterCon`, and `ws2812Con` (composing directly with the wire-waveform theorems!).
   - **Full-Chip HDL Compiler, Structural & Direct `PlumbCore` Hardware Refinement:** `LambdaHDL.Proofs.eval_opt`, `plumbDesign_wf`, `plumbCore_init_safe`, `plumbCore_hassert_always_holds`, `plumbCore_cfgMode_hiz`, `plumbCore_runMode_cfg_immutable`, `plumbCore_outputs_eq_spec`, `plumbCore_streamMode_nonhalting`.
   - **Certified 65,536-Word ISA Bijection (`Plumb.Asm`):** `asm_decode_encode` & `asm_encode_decode` (zero illegal encodings, zero opcode aliasing).
   - **Non-Halting Streaming Host FIFO (`FifoProofs.lean`):** `rxFifoStepExpr_eq_spec` (`rfl`), `stepRxFifo_cnt_le_4`, `stepRxFifo_fifo_ordering`.
   - **Firmware → Wire Waveforms (`∀ b : BitVec 8`):** `uartTx_waveform_exact`, `uartRx_waveform_exact`, `spiMaster_waveform_exact`, `i2cMaster_waveform_exact`, `ws2812b_pulse_width_exact`, `mitm_event_trigger_exact`.
   - **Full-Chip Spec Safety (`SystemProofs.lean`):** `chipOutputs_cfgMode_hiz`, `stepChip_reset_safe`, `stepChip_runMode_imem_xbar_immutable`, `stepChip_disabled_lanes_isolated`.
   - **Hardware Codec Math ($2^{16}$ & $2^{32}$):** `eth_crc32_universal_residue` (`0xDEBB20E3`), `manchester_crc32_single_step`, `usb_crc16_universal_residue` (`0xB001`), `usb_crc5_zero_token`, `nrzi_decode_encode`, `usb_bitstuff_after_six_ones`, `manchester_codec_two_step`.
   - **LambdaHDL RTL ≡ Lean ISA Spec (`∀ t : Nat`):** `laneStepExpr_eq_spec`, `plumbLaneMod_eq_spec`, `delay_preserves_state`, `codecStepExpr_eq_spec`, `plumbCodecMod_eq_spec`, `route16Expr_eq_spec`, `route16_identity`, `setSel64_readback`, `eventXbarExpr_eq_spec`.
2. **Verified Assembler Cross-Check (`scripts/verify_asm_match.py`):**
   Mechanically confirms `firmware/plumb_asm.py` emits bit-identical 16-bit words to all Lean proven ROMs and verifies all **21** shipped `.pasm` programs fit within 64 instructions.
3. **Yosys SAT Equivalence (`test/run_yosys_checks.sh`, 7 SAT proofs):**
   Proves combinational and sequential temporal-induction equivalence from raw LambdaHDL `rtl/gen/plumb_design.sv` → lint-clean Tiny Tapeout `src/*.sv` → Yosys synthesized gate netlists (including `PlumbRxFifo`).
4. **SymbiYosys Unbounded IC3/PDR (`test/plumb_formal.sby`, `abc pdr`):**
   Proves all **21/21** chip-level safety assertions unboundedly (`∀ t ≥ 0`, **`2.23s`**, `DONE (PASS, rc=0)`): `cfg_mode ⇒ uio_oe == 0`, deterministic reset to identity crossbars & `stream_en = 0`, **4× FIFO non-overflow (`cnt <= 4`)**, **IMEM/crossbar/`stream_en` immutability during run mode**, and **disabled-lane state isolation across all 4 lanes**.
5. **261,000+ Cycles of Bit-Exact Lean 4 Lockstep Verification (0 Divergent Bits):**
   - **18/18 cocotb protocol & concurrency tests (160,505 cycles each)** running across Verilator RTL, Icarus Verilog (`-g2012` + `tb.fst`), AND Yosys post-synthesis gate-level simulation with `--x-initial unique` randomized ASIC flip-flop power-up — including **Dynamic Live-Streaming 10BASE-T NIC**, **10BASE-T RX Bridge**, **ISO 11898 CAN 2.0A**, and **Low-Speed USB 1.1**.
   - **100,668-cycle C++ Verilator vs Lean 4 Differential Fuzzer (`test/fuzz_100k.cpp`):** achieves **100% functional ISA coverage** across all 16 opcodes, 16 ALU sub-ops, **15/15 Codec commands**, 4 `WAITPIN`, 4 `JMP`, 3 `WAITEVT`, 4 `HOST_IO`, and **8/8 SPI Loader commands (incl. `stream_en`)** with **zero divergent bits**.

---

## 5. Software & Developer Experience

- **Plumb Studio Zero-Install Browser Playground ([`https://unbalancedparentheses.github.io/plumb/`](https://unbalancedparentheses.github.io/plumb/) · [`docs/playground/index.html`](./playground/index.html)):** Single-file HTML/JS IDE with live 4-lane `.pasm` editing, **custom editable UDP payload box streamed live over SPI (`stream_en=1`) → downloadable Wireshark `.pcap`**, CAN 2.0A live bit-destuffer, USB 1.1 HID, MitM Fault Injection, 4-Lane Kitchen Sink, pan/zoom oscilloscope canvas, and 80-bit CRC-32 codec inspector — cross-verified **bit-exact** against Lean 4 `plumb-golden` across **98,283 cycles** (`make verify-playground`).
- **Assembler (`firmware/plumb_asm.py`):** Supports labels, `.equ` constants, clean mnemonics for all 16 opcodes & 15 codec commands, and emits hex, JSON, or 32-bit SPI loader frames.
- **RP2350 Demo Board Loader (`firmware/rp2350_loader.py`):** MicroPython/Python driver targeting the Tiny Tapeout RP2350 host to reset Plumb, load lane IMEMs, configure pin crossbars, stream live `HOST_RX` packets (`stream_en=1`), and read back `HOST_TX` telemetry.
- **Interactive CLI Simulator & Disassembler (`firmware/plumb_sim.py`):** Compiles/assembles any `.pasm` or Concrete `.con` program, disassembles IMEM words (including all 15 `CODEC_*` sub-ops), executes it on the Lean 4 golden model, and prints an instant ASCII logic-analyzer waveform in the terminal.
- **Concrete → Plumb Compiler (`lean/Plumb/Concrete.lean` & `firmware/concrete/`):** Formally certified Lean 4 compiler (`Plumb.Concrete`) + Python CLI supporting 4 capability-checked Concrete protocols (`uart_tx.con`, `spi_master.con`, `i2c_master.con`, `ws2812_tx.con`), rejecting undeclared hardware access at compile time.

---

## 6. Tapeout-Ready IHP 130nm CMOS5L Routed GDS, Multi-Corner STA, Post-Layout `GL_TEST` & FPGA Bring-Up

![Plumb Routed IHP 130nm CMOS5L Silicon Die Shot](./layout/gds_render.png)

- **Full Routed IHP 130nm CMOS5L (`ihp-sg13cmos5l`) GDS Hardening (`LibreLane 3.1.0.dev4`, `tt_tool.py --harden --pdk ihp-sg13cmos5l`):**
  - **Die & Physical Layout (`8×4` Tiny Tapeout tiles):** `1,724.16 × 710.64 µm` (`1.225 mm²`), **`51.954%` routing utilization**, **`48,847` active cells** (`4,808` FFs + `24,848` multi-input comb + `10,244` buffers + `4,745` hold delay cells + `249` antenna diodes) + `63,207` decap/fill, **`2.428 m`** routed wirelength, **`319,473` vias**, **`17.80 mW`** total power, **`0.252 mV`** worst-case IR drop (`0` power-grid violations).
  - **Post-Layout Multi-Corner OpenSTA @ 50 MHz (`20.0 ns` — `0` setup & `0` hold violations across all 3 corners!):**
    - **Slow (`1.08 V, 125 °C`):** **`+1.913 ns`** setup slack (`55.3 MHz` post-layout Fmax) · **`+0.634 ns`** hold slack.
    - **Typical (`1.20 V, 25 °C`):** **`+6.771 ns`** setup slack (`+8.456 ns` reg-to-reg, `75.6 MHz` post-layout Fmax) · **`+0.305 ns`** hold slack.
    - **Fast (`1.32 V, -40 °C`):** **`+8.533 ns`** setup slack (`+12.394 ns` reg-to-reg) · **`+0.118 ns`** hold slack.
  - **Physical Sign-Off & Official Tiny Tapeout Precheck:** **`0` OpenROAD DRC**, **`0` Magic DRC**, **`0` illegal overlaps**, **`0` antenna violations**, **`0` Netgen LVS errors** (100% netlist/layout match), **`0` Verilator/Yosys warnings**, and **`10/10 ✅` official Tiny Tapeout Precheck** (`KLayout pin label`, `KLayout SG13CMOS5L DRC`, `KLayout zero area`, `KLayout Checks`, `Pin`, `Boundary`, `Layer`, `Cell name`, `Analog pin`, `Verilog syntax`). Full reports archived in [`docs/layout/`](./layout/).
  - **Post-Layout Power-Aware Gate-Level Sim (`GL_TEST`, Icarus Verilog + `tt_um_plumb.pnl.v` + `sg13cmos5l_stdcell.v` + `sg13cmos5l_udp.v`):** **`18/18 PASS`** (**`160,523` cycles**, **0 divergences** vs Lean 4 `plumb-golden`!).
- **FPGA Place & Route (ULX3S 85F, Lattice ECP5):** Places and routes via open-source `yosys synth_ecp5` + `nextpnr-ecp5` using **~14% LUT4s** and **5% DFFs** (`4,808 / 83,640`), closing timing at **`49.22 MHz`** (nearly 2× the 25 MHz board clock, with onboard `US2` 1.5 kΩ `D-` pull-up wired for Low-Speed USB hardware demos).
- **Next Hardware Milestone:** Once the ULX3S 85F boards, RP2350 Pico 2 hosts, and DSLogic Plus 400 MHz logic analyzer arrive in Buenos Aires, we will run the exact same `usb_ls_rx.pasm` + `usb_ls_hid8_tx.pasm` and `eth_10baset_stream_*.pasm` firmware on live silicon against a Linux PC (`lsusb` + HID keystroke capture + live Wireshark packet reception) and capture real oscilloscope/logic-analyzer traces.

- **Real Bugs Caught Mechanically Before Silicon (Why End-to-End Verification Paid Off):**
  1. **Unreset `combLUT` IMEM `X`-Propagation:** Under 4-state Icarus Verilog constrained-random fuzzing, a random jump to an unwritten IMEM address returned `16'hXXXX` — immediately caught in Lean 4 lockstep and fixed by emitting synchronous zero-reset on all 4×64×16 IMEM arrays in `LambdaHDL` (critical for real ASIC flip-flops that power up randomly).
  2. **1-Cycle Manchester FCS Phase Drift:** On our first 10BASE-T Ethernet prototype, Lane 3's CRC-32 FCS handoff shifted by 1 cycle relative to Lane 2's 25-cycle Manchester half-bit grid — caught instantaneously by our independent IEEE 802.3 Manchester decoder and closed by proving `manchester_crc32_single_step` in Lean 4.
  3. **SymbiYosys Frame-0 FIFO Induction Edge Case:** Adding `PlumbRxFifo`'s 4-deep streaming ring buffers initially failed `abc pdr` on frame 0 (before `rst_n` had asserted) — gating `f_past_valid` verified all **21/21** unbounded safety invariants across `∀ t ≥ 0` in `2.23s`.
  4. **Post-Layout Power-Aware `GL_TEST` `UNIT_DELAY=#1` Reset Settling:** Running `18/18` cocotb tests on the real 48,847-stdcell `tt_um_plumb.pnl.v` netlist caught power-on `X` at `t = 1 ns` before the first clock edge; settling one reset clock in `PlumbHarness.reset()` brought real post-layout `GL_TEST` to **`18/18 PASS` (`160,523` cycles, `0` divergences)**.
  5. **`leanprof`-Guided 2.13× Runtime & 2.64× Proof-Elaboration Speedup:** Profiling with [`leanprof`](https://github.com/unbalancedparentheses/leanprof) revealed `route16` taking `50.68%` of golden-model runtime and `1,920×` redundant `BEq (BitVec 4)` syntheses in proof elaboration — fixed via `route16Fast`, `match op.toNat`, `BitVec.reduceBEq`, and explicit `termination_by`.

---

## 7. AI-Assisted Design & Verification Disclosure

In the spirit of Jane Street's request for transparency on AI-assisted hardware design:

- **Where AI assisted:** Architecture iteration, LambdaHDL RTL authoring, Lean 4 proof tactic engineering, assembly firmware prototyping, cocotb testbench authoring, Plumb Studio browser playground, and documentation drafting were developed collaboratively with AI coding assistants (Antigravity / LLM agents).
- **Why verification is the centerpiece:** Zero lines of RTL, firmware, or documentation are trusted on faith. Every core datapath claim is checked by independent, non-AI authorities: the **Lean 4 kernel** (**50 theorems**, zero `sorryAx`), **Yosys SAT / ABC**, **LibreLane 3.1.0.dev4 + OpenROAD + Magic DRC + Netgen LVS + KLayout Precheck + Multi-Corner OpenSTA** on the exact **IHP 130nm CMOS5L (`ihp-sg13cmos5l`)** PDK, **SymbiYosys IC3/PDR (`abc pdr`)**, **Verilator + Icarus Verilog (RTL & post-layout power-aware `GL_TEST`)**, **independent Python protocol decoders / Virtual USB 1.1 Host / IEEE 802.3 Ethernet `.pcap` CRC-32 verifier / ISO 11898 CAN 2.0A destuffer**, and **`nextpnr-ecp5`** FPGA timing closure. Run `make submission-check` to audit every competition deliverable in one command.
