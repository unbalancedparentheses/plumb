# Plumb — Hardware Bill of Materials (BOM)

**Prices checked:** November 25–26, 2026 (US list prices, excluding international shipping, courier fees, and Argentina import taxes).  
**Order timing:** Order **Must-Have** items in **Week 0** (shipping to Argentina takes 1–3 weeks). Simulation and Lean development require no hardware.

---

## Must-Have ($784)

| Item | Qty | Total (USD) | Source | Price Basis | Notes |
| --- | --: | ----------: | --- | --- | --- |
| ULX3S 85F FPGA board (Lattice ECP5, open toolchain) | 2 | $470 | Mouser (`CS-ULX3S-03`) | checked | Primary bring-up board; Yosys + nextpnr-ecp5 |
| DSLogic Plus logic analyzer (16 ch, 400 MHz) | 1 | $149 | DreamSourceLab / Amazon | checked | Needed for USB-speed waveform capture |
| Raspberry Pi Pico 2 (RP2350) | 3 | $15 | Raspberry Pi resellers | checked | Stands in for Tiny Tapeout demo-board host loader |
| USB-UART adapters (CP2102 or FT232) | 3 | $30 | Amazon / MercadoLibre | estimate | UART bring-up and serial debugging |
| USB breakouts, cables, jumpers, breadboards | 1 | $50 | Amazon / MercadoLibre | estimate | General prototyping + USB D+/D− breakout |
| Pmod protoboards, pull-ups, 1.5kΩ USB resistor | 1 | $30 | Mouser / DigiKey / local | estimate | **Required for LS USB on 3.3V pins:** 1.5kΩ pull-up on D− + series resistors |
| Real target devices (USB keyboard, SPI flash, I2C EEPROM & sensors) | 1 | $40 | MercadoLibre / local | estimate | Real-world targets for FPGA + MitM demos |
| **Must-Have Subtotal** | | **$784** | | | |

---

## Nice-to-Have ($890)

| Item | Qty | Total (USD) | Source | Price Basis | Notes |
| --- | --: | ----------: | --- | --- | --- |
| Rigol DHO804 oscilloscope (70 MHz, 4 ch) | 1 | $390 | Rigol NA / Amazon ($459 DigiKey list) | checked | Signal integrity & USB D+/D− edges (2-ch DHO802 is $314); silicon arrives ~Q1 2028 so not urgent for silicon itself |
| Bench power supply with current limit | 1 | $75 | Amazon / local | estimate | Protects $235 ULX3S boards from wiring mistakes |
| Pinecil V2 soldering iron ($26) + tips, flux, solder | 1 | $65 | pine64.com | estimate | Assembling Pmods and USB resistor networks |
| Tang Nano 20K FPGA board | 2 | $86 | Amazon | checked | Cheap personal FPGA per contributor (Gowin open-source toolchain) |
| Digilent Cmod A7-35T FPGA board | 1 | $104 | DigiKey | checked | Xilinx cross-check (requires Vivado) |
| 8-ch logic analyzer clones (sigrok-compatible) | 2 | $30 | Amazon / MercadoLibre | estimate | Cheap extra analyzers for UART/SPI/I2C |
| Powered USB hub with per-port switches | 1 | $40 | Amazon | estimate | Protects host laptop ports during USB bring-up |
| Tiny Tapeout FPGA Development Kit (EUR 90) | 1 | $100 | store.tinytapeout.com | checked | Optional; standard demo board isn't sold alone and winners get one free |
| **Nice-to-Have Subtotal** | | **$890** | | | |

---

## Summary & Compute Budget

| Category | Cost (USD) |
| --- | ---------: |
| Must-have hardware | $784 |
| Nice-to-have hardware | $890 |
| **All hardware combined** | **$1,674** |
| Optional build machine (many-core Linux desktop or cloud instances) | $1,000–$2,000 (or hourly cloud) |
| LLM API usage (Lean proofs, RTL, tests) | ~$200–$500 / month (estimate) |
| Fabrication (if we win Jane Street competition) | **$0** (paid by Jane Street) |

### Hardware Notes
- **Tiny Tapeout Demo Board:** Not sold standalone (full dev kits are EUR 150–300), and competition winners receive one free with their chip—skip buying it.
- **Low-Speed USB Electricals:** Running 1.5 Mbps USB on 3.3V GPIO requires a **1.5 kΩ pull-up resistor on D−** (signals low-speed device to the PC host) plus small series termination resistors (~22–33 Ω) on a Pmod protoboard.
