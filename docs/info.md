## How it works

**Plumb** is a formally verified, general-purpose, cycle-exact 4-lane programmable protocol emulator ASIC designed in **Lean 4 + LambdaHDL** for the [Jane Street Protocol Emulator ASIC Competition](https://blog.janestreet.com/protocol-emulator-asic-competition/) (`8×4` tiles, IHP 130nm CMOS5L).

Instead of fixed UART, SPI, or I2C peripherals, Plumb executes small 16-bit cycle-exact programs loaded after reset from the Tiny Tapeout demo board's RP2350 host microcontroller. The entire 4-lane chip hierarchy (`PlumbCore`) is generated directly from Lean 4 by [`LambdaHDL`](https://github.com/unbalancedparentheses/lambda-hdl) (emitting both SystemVerilog and FIRRTL 4.0):

- **4 Concurrent Protocol Lanes (`PlumbLaneStep` ×4):** Each lane has 64 × 16-bit instructions, four 8-bit registers (`r0..r3`), 4 logical outputs + 4 output-enables (for true open-drain I2C / CAN / 1-Wire and differential bidirectional USB / 10BASE-T), a cycle-exact 8-bit `delay` timer, edge-triggered `WAITPIN`, and 1-cycle bit shift instructions (`OUTBIT`/`INBIT`).
- **16×16 Pin Crossbar (`PlumbPinXbar` ×3):** Routes any lane's logical inputs, outputs, and output-enables to any of the 24 digital pins (`ui_in`, `uo_out`, `uio`). Resets to a clean identity mapping.
- **Shared 32-Bit CRC / LFSR / Line-Codec Engine (`PlumbCodecStep`):** Programmable up to 32-bit reflected polynomial (IEEE 802.3 Ethernet CRC-32 `0xEDB88320`, USB 1.1 CRC-16 `0xA001`, USB 1.1 CRC-5 `0x0014`, custom LFSRs), NRZI encode/decode, automatic USB 6-ones bit-stuffing, and single-step-CRC IEEE 802.3 Manchester line coding.
- **Inter-Lane Event Crossbar (`PlumbEventXbar`):** 4-channel broadcast event bus enabling zero-suppressed 10BASE-T packet streaming, concurrent multi-protocol bridging, protocol-aware Man-in-the-Middle (MitM), and cycle-exact fault injection.
- **4 × Non-Halting 4-Deep Streaming Host RX FIFOs (`PlumbRxFifo`):** Enable `stream_en = 1` (SPI cmd `0x8`) to push arbitrary dynamic `0x5` payload bytes over `ui_in[6:5]` while `cfg_mode = 0` and all 4 lanes run uninterrupted at 50 MHz with zero pause and zero jitter!
- **Host SPI Configuration Loader (Guarded Atomic Rules in `PlumbCore`):** Assert `ui_in[7] = 1` (`CFG_MODE`) and shift 32-bit MSB-first commands on `ui_in[6]` (`CFG_SCLK`) and `ui_in[5]` (`CFG_MOSI`) to load lane programs, remap the pin crossbar, push/read host mailboxes, enable live streaming, and enable lanes.

![Plumb Routed IHP 130nm CMOS5L Silicon Die Shot](./layout/gds_render.png)

### Formal Verification & Post-Layout IHP 130nm CMOS5L Silicon Sign-Off

- **50 Machine-Checked Lean 4 Theorems (`0 sorryAx`):** Covers `LambdaHDL.Proofs.eval_opt`, full-chip static well-formedness (`plumbDesign_wf`), **6 direct `PlumbCore` hardware refinement & safety theorems**, **certified capability-checked Concrete → Plumb compiler across ALL 4 Concrete protocols (`uartTx`, `spiMaster`, `i2cMaster`, `ws2812`)**, **total 65,536-word ISA bijection (`Plumb.Asm`)**, **3 streaming FIFO invariants**, universal **IEEE 802.3 CRC-32 (`0xDEBB20E3`) & USB CRC-16 (`0xB001`)** proofs, `∀ t : Nat` sequential refinement, and universal 256-byte wire waveform proofs.
- **Routed IHP 130nm CMOS5L GDS (`LibreLane 3.1.0.dev4`, `ihp-sg13cmos5l`, `8×4` tiles = `1.225 mm²`):**
  - `51.954%` routing utilization, `48,847` active stdcells (`4,808` FFs) + `63,207` decap/fill, `2.428 m` wirelength, `319,473` vias, **`17.80 mW`** total power, `0.252 mV` worst IR drop.
  - **Multi-corner post-layout OpenSTA @ 50 MHz (`20.0 ns`, `0` violations):** Slow (`1.08 V, 125 °C`) **`+1.913 ns`** setup (`55.3 MHz`) / `+0.634 ns` hold · Typ (`1.20 V, 25 °C`) **`+6.771 ns`** setup (`75.6 MHz`) / `+0.305 ns` hold · Fast (`1.32 V, -40 °C`) **`+8.533 ns`** setup / `+0.118 ns` hold.
  - **Sign-off:** **`0` OpenROAD DRC, `0` Magic DRC, `0` antenna, `0` Netgen LVS errors, `10/10 ✅` official Tiny Tapeout Precheck**, and **`18/18 PASS` power-aware post-layout `GL_TEST` (`160,523` cycles, `0` divergences vs Lean 4)** — plus **7/7 Yosys SAT**, **21/21 SymbiYosys `abc pdr`** (`2.23s`), **100,668-cycle** C++ fuzzer (100% ISA coverage), and **Plumb Studio** interactive browser playground (`98,283` cycles bit-exact).

## How to test

1. Hold `rst_n = 0` for at least 2 clock cycles, then release `rst_n = 1`.
2. Set `ui_in[7] = 1` (`CFG_MODE`) and shift 32-bit SPI loader commands over `ui_in[6]` (`CFG_SCLK`) and `ui_in[5]` (`CFG_MOSI`) using `firmware/rp2350_loader.py` and programs assembled with `firmware/plumb_asm.py`:
   - `0x1`: Write 16-bit instruction to `(lane, addr)`
   - `0x2`: Set 4-bit `lane_en` mask
   - `0x3` / `0x4`: Remap output/input pin crossbar channels
   - `0x5` / `0x7`: Push host-to-lane 4-deep RX FIFO byte / select `uo_out` readback lane
   - `0x6`: Soft-reset lane, FIFO & codec state while preserving loaded IMEM
   - `0x8`: Enable/disable non-halting live streaming mode (`stream_en`) for zero-pause `0x5` pushes while `cfg_mode = 0`
   - `0x9`: Configure the 10BASE-T transmit serializer (lanes feed it bytes with `HOST_TX`; it sends preamble, SFD, Manchester at 10 Mbit/s and the FCS on one lane's TX+/TX- outputs; see `docs/ISA.md`)
3. Drop `ui_in[7] = 0` to run all enabled lanes concurrently in cycle-exact lockstep (and optionally stream live `0x5` payloads on `ui_in[6:5]` when `stream_en = 1`).

## External hardware

- **UART:** USB-UART adapter (CP2102/FT232) on `uo[0]`/`ui[0]`.
- **SPI:** Any 3.3V SPI flash or peripheral on `uo[0..2]` + `ui[0]`.
- **I2C / CAN 2.0A / Dallas 1-Wire:** Open-drain pull-up resistors (4.7 kΩ to 3.3V, or CAN transceiver such as TJA1051/SN65HVD230) on `uio[0]` (SDA/CAN/DQ) and `uio[1]` (SCL).
- **Low-Speed USB 1.1 (1.5 Mbps):** USB breakout Pmod with a **1.5 kΩ pull-up resistor on D−** (`uio[1]`) and 22–33 Ω series resistors on `uio[0]` (D+) and `uio[1]` (D−).
- **10BASE-T Ethernet (10 Mbps):** RJ45 MagJack (1:1 isolation transformer) driven differentially from `uio[1:0]` (or `uio[5:4]`) via 47–100 Ω series termination resistors.
