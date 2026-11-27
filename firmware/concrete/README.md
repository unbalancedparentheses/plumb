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
- **Exact Register Allocation & IMEM Bound Checking:**
  - Maps `let mut` bindings and `for _ in 0..N` loop counters onto Plumb's 4 lane registers (`r0..r3`) and checks the 64-instruction per-lane IMEM limit.
- **Verified End-to-End Execution:**
  - `uart_tx.con` compiles to 13/64 Plumb instructions and is verified in `test_09_concrete_compiled_firmware` (cocotb + Verilator/Icarus + Lean 4 golden lockstep).
  - `spi_master.con` compiles to 16/64 Plumb instructions and is verified end-to-end against an independent SPI Mode-0 slave in `test_09_concrete_compiled_firmware`.

## Quick Usage

```bash
python3 firmware/concrete/concrete_to_plumb.py firmware/concrete/uart_tx.con --emit pasm
python3 firmware/concrete/concrete_to_plumb.py firmware/concrete/spi_master.con --emit hex
```
