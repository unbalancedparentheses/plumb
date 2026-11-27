## How it works

**Plumb** is a formally verified, general-purpose, cycle-exact 4-lane programmable protocol emulator ASIC designed in **Lean 4 + Sparkle** for the Jane Street Protocol Emulator ASIC Competition.

Instead of fixed UART, SPI, or I2C peripherals, Plumb executes small 16-bit cycle-exact programs loaded after reset from the Tiny Tapeout demo board's RP2350 host microcontroller:

- **4 Concurrent Protocol Lanes (`Plumb_RTL_plumbLane`):** Each lane has 64 × 16-bit instructions, four 8-bit registers (`r0..r3`), 4 logical outputs + 4 output-enables (for true open-drain I2C / bidirectional USB), a cycle-exact `delay` timer, edge-triggered `WAITPIN`, and 1-cycle bit shift instructions (`OUTBIT`/`INBIT`).
- **16×16 Pin Crossbar (`Plumb_RTL_route16Sig`):** Routes any lane's logical inputs, outputs, and output-enables to any of the 24 digital pins (`ui_in`, `uo_out`, `uio`). Resets to a clean identity mapping.
- **Shared CRC / LFSR / Line-Codec Engine (`Plumb_RTL_plumbCodec`):** Programmable 16-bit reflected polynomial (USB 1.1 CRC5 `0x0014`, USB 1.1 CRC16 `0xA001`, custom LFSRs), NRZI encode/decode, automatic USB 6-ones bit-stuffing, and Manchester line coding.
- **Inter-Lane Event Crossbar (`Plumb_RTL_eventXbarSig`):** 4-channel broadcast event bus enabling concurrent multi-protocol bridging, protocol-aware Man-in-the-Middle (MitM), and cycle-exact fault injection.
- **Host SPI Configuration Loader:** Assert `ui_in[7] = 1` (`CFG_MODE`) and shift 32-bit MSB-first commands on `ui_in[6]` (`CFG_SCLK`) and `ui_in[5]` (`CFG_MOSI`) to load lane programs, remap the pin crossbar, push/read host mailboxes, and enable lanes.

### Formal Verification

All core hardware blocks are written in Sparkle (Lean 4 HDL) and proven bit-exact against an executable Lean 4 ISA model by mathematical induction (`0 sorryAx`), combined with Yosys SAT equivalence against the synthesized gate netlist, SymbiYosys k-induction safety proofs, and 21,421+ cycles of cocotb/Verilator bit-exact lockstep testing.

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
