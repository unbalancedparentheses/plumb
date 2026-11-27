# Concrete → Plumb ISA v1 Prototype Compiler

Plumb's long-term firmware story targets **Concrete** (`lambdaclass/concrete`), LambdaClass's Lean-verified systems language with explicit capabilities and contract annotations.

This directory contains a working **Concrete → Plumb ISA v1 prototype compiler** (`concrete_to_plumb.py`) for a capability-checked hardware protocol subset:

- **Compile-time Capability Enforcement (`with(...)`):**
  - `pins::*` requires `with(Pins)`
  - `timing::*` requires `with(Timing)`
  - `host::*` requires `with(HostIO)`
  - `events::*` requires `with(Events)`
  - `codec::*` requires `with(Codec)`
  - Calling any hardware intrinsic without its declared capability fails compilation immediately.
- **Verified Concrete Protocol Suite (All 4 Run Concurrently in `test_09_concrete_compiled_firmware`!):**
  - `uart_tx.con` (14/64 inst) — 8N1 UART Transmitter
  - `spi_master.con` (17/64 inst) — Full-Duplex SPI Master (Mode 0)
  - `i2c_master.con` (31/64 inst) — Open-Drain I2C Master
  - `ws2812_tx.con` (19/64 inst) — WS2812B Asymmetric Pulse-Width LED Driver

## Quick Usage

```bash
python3 firmware/concrete/concrete_to_plumb.py firmware/concrete/ws2812_tx.con --emit pasm
python3 firmware/plumb_sim.py firmware/concrete/ws2812_tx.con --rx 0xA6 --cycles 150 --disasm
```
