# Plumb — Hardware Bill of Materials

**Plan as of December 2, 2026.** Bring-up board: **Sipeed Tang Nano 20K** (Gowin GW2AR-18). Plumb
fits in 76% of its LUTs and meets timing at 49.5 MHz (`make fpga-tn20k`). The ULX3S is dropped: it
could not be bought locally in time, and on its ECP5 the design reaches only 43.2 MHz.

Hardware is bought in two places: Amazon.es in Barcelona (items not available in Argentina) and
Buenos Aires (everything else). Prices are approximate, checked in late November and early
December 2026. Simulation and Lean work need no hardware.

---

## Bought in Barcelona (Amazon.es)

| Item | Qty | Approx. (EUR) | Notes |
| --- | --: | --: | --- |
| Sipeed Tang Nano 20K, headers soldered | 3 | 105–120 | One per bring-up bench plus a spare. Check the header pin numbers in `fpga/tangnano20k/tn20k_plumb.cst` against the board before wiring |
| Logic analyzer: DSLogic Plus (16 ch, 400 MHz), or Kingst LA2016 | 1 | ~150 / ~100 | USB and SWD captures. Confirm the exact DSLogic variant on the listing |
| Raspberry Pi Debug Probe | 1 | ~14 | Second SWD probe; cross-checks the Plumb SWD host |
| USB-C soldering iron (Pinecil or FNIRSI) + tips, flux, solder | 1 | 35–50 | USB resistor networks, RJ45 wiring |
| HR911105A RJ45 modules (with magnetics) | 3 | 10–15 | Ethernet framing to a real NIC (1 Mbit/s; see the write-up) |
| Rigol DHO804 oscilloscope (optional) | 1 | 400–450 | USB D+/D− edges and signal integrity |

## Bought in Buenos Aires

| Item | Qty | Notes |
| --- | --: | --- |
| Raspberry Pi Pico 2 (RP2350) | 3 | Host loader (stands in for the Tiny Tapeout demo board) and SWD demo target |
| USB isolator (ADuM3160 board) | 1 | Protects the laptop during USB bring-up |
| USB-UART adapters (CP2102 or FT232) | 2 | UART bring-up |
| USB-Ethernet adapter | 1 | The NIC the Ethernet frames go to |
| Breadboards, jumpers, USB breakouts, 1.5 kΩ and 22–33 Ω resistors | — | Low-speed USB on 3.3 V needs 1.5 kΩ on D− and series resistors |
| Demo targets: USB keyboard, SPI flash, I2C EEPROM/sensor, WS2812B strip | — | Real devices for the demo video |

## Argentina import note

Courier shipments under USD 400 FOB pay only IVA, up to 5 such shipments per year (Decreto
604/2026). Carrying the Barcelona items in luggage avoids this entirely.

## Not needed

- **Tiny Tapeout demo board:** not sold alone; winners receive one with their chip.
- **Fabrication:** paid by Jane Street if Plumb is selected.
