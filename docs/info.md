## How it works

**Plumb** is a formally verified, general-purpose, cycle-exact 4-lane programmable protocol emulator ASIC designed in **Lean 4 + LambdaHDL** for the Jane Street Protocol Emulator ASIC Competition.

Instead of fixed UART, SPI, or I2C peripherals, Plumb executes small 16-bit cycle-exact programs loaded after reset from the Tiny Tapeout demo board's RP2350 host microcontroller. The entire 4-lane chip hierarchy (`PlumbCore`) is generated directly from Lean 4 by `LambdaHDL` (emitting both SystemVerilog and FIRRTL 4.0):

- **4 Concurrent Protocol Lanes (`PlumbLaneStep` ×4):** Each lane has 64 × 16-bit instructions, four 8-bit registers (`r0..r3`), 4 logical outputs + 4 output-enables (for true open-drain I2C / bidirectional USB), a cycle-exact `delay` timer, edge-triggered `WAITPIN`, and 1-cycle bit shift instructions (`OUTBIT`/`INBIT`).
- **16×16 Pin Crossbar (`PlumbPinXbar` ×3):** Routes any lane's logical inputs, outputs, and output-enables to any of the 24 digital pins (`ui_in`, `uo_out`, `uio`). Resets to a clean identity mapping.
- **Shared 32-Bit CRC / LFSR / Line-Codec Engine (`PlumbCodecStep`):** Programmable up to 32-bit reflected polynomial (IEEE 802.3 Ethernet CRC-32 `0xEDB88320`, USB 1.1 CRC-16 `0xA001`, USB 1.1 CRC-5 `0x0014`, custom LFSRs), NRZI encode/decode, automatic USB 6-ones bit-stuffing, and IEEE 802.3 Manchester line coding.
- **Inter-Lane Event Crossbar (`PlumbEventXbar`):** 4-channel broadcast event bus enabling zero-suppressed 10BASE-T packet streaming, concurrent multi-protocol bridging, protocol-aware Man-in-the-Middle (MitM), and cycle-exact fault injection.
- **Host SPI Configuration Loader (Guarded Atomic Rules in `PlumbCore`):** Assert `ui_in[7] = 1` (`CFG_MODE`) and shift 32-bit MSB-first commands on `ui_in[6]` (`CFG_SCLK`) and `ui_in[5]` (`CFG_MOSI`) to load lane programs, remap the pin crossbar, push/read host mailboxes, and enable lanes.

### Formal Verification & Silicon Metrics

The full chip is written in **LambdaHDL** (Lean 4) and proven bit-exact against an executable Lean 4 ISA model by mathematical induction (**34 theorems, `0 sorryAx`** including total 65,536-word ISA bijection, universal IEEE 802.3 CRC-32 & USB CRC-16 residues, and direct `PlumbCore` hardware safety theorems), combined with Yosys SAT equivalence against the synthesized gate netlist, SymbiYosys IC3/PDR unbounded safety proofs (`1.77s`), **15/15** cocotb bit-exact lockstep tests (Verilator, Icarus `-g2012`, and randomized-FF gate sim — incl. both **Low-Speed USB 1.1** and **10BASE-T Ethernet UDP**), and a **100,074-cycle** C++ differential fuzzer with **100% functional ISA coverage** (15/15 codec commands). Synthesized directly to **IHP 130nm CMOS5L (`ihp-sg13cmos5l`)**: `460,411 µm²` (`37.6%` of `8×4` area) with `+12.14 ns` typ / `+7.74 ns` slow (`1.08V, 125C`) pre-layout setup slack at 50 MHz.

## How to test

1. Hold `rst_n = 0` for at least 2 clock cycles, then release `rst_n = 1`.
2. Set `ui_in[7] = 1` (`CFG_MODE`) and shift 32-bit SPI loader commands over `ui_in[6]` (`CFG_SCLK`) and `ui_in[5]` (`CFG_MOSI`) using `firmware/rp2350_loader.py` and programs assembled with `firmware/plumb_asm.py`:
   - `0x1`: Write 16-bit instruction to `(lane, addr)`
   - `0x2`: Set 4-bit `lane_en` mask
   - `0x3` / `0x4`: Remap output/input pin crossbar channels
   - `0x5` / `0x7`: Push host-to-lane mailbox byte / select `uo_out` readback lane
   - `0x6`: Soft-reset lane & codec state while preserving loaded IMEM
3. Drop `ui_in[7] = 0` to run all enabled lanes concurrently in cycle-exact lockstep.

## External hardware

- **UART:** USB-UART adapter (CP2102/FT232) on `uo[0]`/`ui[0]`.
- **SPI:** Any 3.3V SPI flash or peripheral on `uo[0..2]` + `ui[0]`.
- **I2C:** Open-drain pull-up resistors (4.7kΩ to 3.3V) on `uio[0]` (SDA) and `uio[1]` (SCL) connected to any I2C sensor/EEPROM.
- **Low-Speed USB (1.5 Mbps):** USB breakout Pmod with a **1.5 kΩ pull-up resistor on D−** (`uio[1]`) and 22–33 Ω series resistors on `uio[0]` (D+) and `uio[1]` (D−).
