# Plumb — End-to-End Verification Report

Plumb closes the full formal verification chain from **Concrete & assembled protocol firmware waveforms** down through the **Lean 4 ISA & full-chip model**, **LambdaHDL-generated hierarchical SystemVerilog + FIRRTL 4.0**, **Tiny Tapeout sanitized `src/*.sv`**, **Yosys SAT equivalence**, **post-synthesis gate-level simulation**, **100,066-cycle 100%-ISA-coverage differential fuzzing**, and **SymbiYosys IC3/PDR unbounded proofs**.

All results below are reproducible locally in one command:

```bash
nix develop --command make all
```

---

## 1. Machine-Checked Lean 4 Proof Suite (26 Headline Theorems — `0 sorry`, `0 sorryAx`)

Audited mechanically by the Lean 4 kernel via `lean/Plumb/Proofs/AxiomAudit.lean`:

| Module | Theorem | Guarantee |
| --- | --- | --- |
| `LambdaHDL.Proofs` | `eval_opt` | **Unconditional HDL optimizer soundness:** `HExpr.opt` preserves exact evaluation for EVERY `HExpr` across all bitwidths, muxes, and environments |
| `SystemProofs` | `plumbDesign_wf` | **Full-chip static well-formedness (`rfl`):** `LambdaHDL.Check.checkDesign plumbDesign = .ok ()` — zero combinational loops, zero undefined signals, exact port/type ABI across all 5 modules (`PlumbCore` + 4 submodules) |
| `LaneProofs` | `laneStepExpr_eq_spec` | Optimized LambdaHDL `laneStepExpr.opt` (emitted to `PlumbLaneStep`) equals `Plumb.Spec.stepLaneBits` across **all 16 opcodes**, **all 72-bit states**, and **all inputs** |
| `LaneProofs` | `plumbLaneMod_eq_spec` | **Sequential induction over `∀ t : Nat`:** stepping `plumbLaneMod` via `LambdaHDL.stepModule` matches `laneTrace` at every cycle `t ≥ 0` |
| `LaneProofs` | `delay_preserves_state` | Multi-cycle `delay` stalls strictly preserve `pc`, `outPin`, and `outOe` while decrementing `delay` by 1/cycle |
| `CodecProofs` | `codecStepExpr_eq_spec` | Optimized LambdaHDL `codecStepExpr.opt` (emitted to `PlumbCodecStep`) equals `Plumb.Spec.stepCodecBits` for all states, commands, data, and bit inputs |
| `CodecProofs` | `plumbCodecMod_eq_spec` | **Sequential induction over `∀ t : Nat`:** stepping `plumbCodecMod` via `LambdaHDL.stepModule` matches `codecTrace` at every cycle `t ≥ 0` |
| `CodecProofs` | `nrzi_decode_encode` | `nrziDecodeBit prev (nrziEncodeBit prev b) = b` for all `prev, b` |
| `CodecProofs` | `usb_crc5_zero_token` | USB 1.1 CRC5 (`poly=0x0014, init=0x001F`) exact token checksum (`0x02`) and residue (`0x06`) |
| `CodecProofs` | `usb_crc16_universal_residue` | For **all 65,536** 16-bit remainders `rem`, appending `~rem` LSB-first through `poly=0xA001` yields the USB 1.1 magic residue `0xB001` |
| `CodecProofs` | `usb_bitstuff_after_six_ones` | 6 consecutive `1` bits assert `stuffReq = 1`; `STUFF_BIT` toggles NRZI, clears `onesCnt`/`stuffReq`, and preserves `crc` |
| `CodecProofs` | `manchester_codec_two_step` | Two `CODEC_FEED` steps in Manchester mode (`0x8`) emit exact IEEE 802.3 `(~~~b, b)` and restore phase `nrziState = 1` |
| `CrossbarProofs` | `route16Expr_eq_spec` | Optimized LambdaHDL `route16Expr.opt` (emitted to `PlumbPinXbar`) equals `Plumb.Spec.route16` for all inputs & configs |
| `CrossbarProofs` | `route16_identity` | Default reset crossbar (`0xFEDCBA9876543210`) is the exact identity map on all 16 pins |
| `CrossbarProofs` | `setSel64_readback` | Reprogramming any channel `idx` writes exact 4-bit selector `val` without disturbing other channels |
| `CrossbarProofs` | `eventXbarExpr_eq_spec` | Optimized LambdaHDL `eventXbarExpr.opt` (emitted to `PlumbEventXbar`) equals `Plumb.Spec.eventXbar` |
| `FirmwareProofs` | `uartTx_waveform_exact` | **Universal over all 256 bytes `b : BitVec 8`:** exact `START=0`, `b[0]..b[7]` LSB-first at 4-cycle spacing, and `STOP=1` |
| `FirmwareProofs` | `uartRx_waveform_exact` | **Universal over all 256 bytes `b : BitVec 8`:** 8N1 UART input waveform recovers exact `b` in `hostTx` with `hostTxVld = 1` |
| `FirmwareProofs` | `spiMaster_waveform_exact` | **Universal over all 256 bytes `b : BitVec 8`:** exact MSB-first `MOSI = b[7-k]`, `SCLK=1`, `CS_n=0` on every rising edge, and `CS_n=1` at end |
| `FirmwareProofs` | `i2cMaster_waveform_exact` | **Universal over all 256 bytes `b : BitVec 8`:** open-drain safety (`outPin=0`), `START`, all 8 inverted `SDA_oe` bits while `SCL_oe=0`, and `STOP` |
| `FirmwareProofs` | `ws2812b_pulse_width_exact` | **Universal over all 256 bytes `b : BitVec 8`:** exact asymmetric pulse-width duty-cycle encoding for every bit `b[7-k]` |
| `FirmwareProofs` | `mitm_event_trigger_exact` | Lane 0 `EVTOUT 1` wakes Lane 1 from `WAITEVT 1` and flips Lane 1's output pin on exact cycle `t = 4` |
| `SystemProofs` | `chipOutputs_cfgMode_hiz` | Global chip safety: `cfgMode = true ⇒ uioOe = 0#8` for any `ChipState` |
| `SystemProofs` | `stepChip_reset_safe` | Global chip reset: `rstN = false` resets crossbars to identity, disables all lanes, and zeroes all outputs |
| `SystemProofs` | `stepChip_runMode_imem_xbar_immutable` | Global run-mode immutability: `uiIn[7]=0` preserves all 4 IMEMs, `inSel64`, `outSel64`, and `laneEn` |
| `SystemProofs` | `stepChip_disabled_lanes_isolated` | Global disabled-lane isolation: any lane `i ∈ {0..3}` with `laneEn[i]=0` is strictly frozen |

Additionally, `scripts/verify_asm_match.py` (`make verify-asm`) confirms `firmware/plumb_asm.py` emits bit-identical 16-bit machine words to all Lean proven ROMs and verifies all 13 shipped `.pasm` programs fit within 64 instructions.

---

## 2. Cycle-by-Cycle Lockstep Simulation (14/14 cocotb Tests — Verilator, Icarus & Gate-Level)

Every single cycle compares `(uo_out, uio_out, uio_oe)` bit-for-bit against compiled Lean 4 `plumb-golden` AND validates wire waveforms with independent protocol decoders:

| Test | Protocol / Scenario | Result |
| --- | --- | :-: |
| `test_01_uart_tx_and_crossbar` | UART TX (8N1, `0xA5` & `0x3C`) + dynamic Pin Crossbar mirror onto `uo_out[5]` | PASS |
| `test_02_uart_rx` | UART RX (8N1, `0xD3`) driven by independent TX + `HOST_TX` readback | PASS |
| `test_03_spi_master_full_duplex` | SPI Master Mode 0 (`MOSI=0x9E`, `MISO=0x6B`) vs independent SPI slave | PASS |
| `test_04_i2c_open_drain_master` | Open-drain I2C Master on `uio[0..1]` (`START`, `0xA6`, slave `ACK=0`, `STOP`) | PASS |
| `test_05_usb_ls_codec_and_bitstuff` | Low-Speed USB differential `J/K/SE0` on `0xFF` (triggers bit-stuffing!) + HW CRC16 check | PASS |
| `test_06_concurrent_multilane_and_mitm_fault_inject` | 3 concurrent protocols: Lane 0 UART RX (`0x42`) → Event Crossbar → Lane 1 MitM glitch + Lane 3 SPI | PASS |
| `test_07_constrained_random_4lane_lockstep` | Constrained-random 4-lane programs across all 16 opcodes, random crossbars, codec contention & soft-reset | PASS |
| `test_08_usb_ls_bidirectional_hid_enumeration` | Bidirectional Low-Speed USB 1.1: `SETUP → DATA0 → ACK(0xD2)`, `IN → DATA1(0xFF, stuffed=2, CRC16=0xB001)`, `IN → DATA1('a'/0x04, CRC16=0xB001)` | PASS |
| `test_09_concrete_compiled_firmware` | Capability-checked **Concrete** compiler (negative capability check + ALL 4 Concrete protocols `uart_tx.con`, `spi_master.con`, `i2c_master.con`, `ws2812_tx.con` running concurrently!) | PASS |
| `test_10_ws2812b_neopixel` | WS2812B asymmetric pulse-width LED protocol (`0xA6`, exact `T0H=5` / `T1H=11` widths) | PASS |
| `test_11_onewire_single_pin_master` | Dallas 1-Wire single-pin open-drain Master (Reset + Presence + WR `0xCC` + RD `0x5B` on `uio[0]`) | PASS |
| `test_12_manchester_codec_loopback` | Hardware Manchester Codec mode (`0x08`) TX→RX loopback (`0x73`) | PASS |
| `test_13_usb_ls_8byte_hid_keyboard_report` | **Full 8-Byte USB 1.1 HID Boot Keyboard Report** (`00000b0000000000` + hardware CRC16 `residue == 0xB001`, 64/64 inst!) | PASS |
| `test_14_4lane_simultaneous_kitchen_sink` | **All 4 Lanes Concurrent:** UART (`0x55`) + WS2812B (`0xC9`) + Open-Drain I2C (`0x7E`) + Full-Duplex SPI (`0xB4/0x2D`) | PASS |

All 14 tests pass identically across **Verilator RTL**, **Icarus Verilog `-g2012` (`tb.fst`)**, AND **Yosys post-synthesis gate-level simulation with `--x-initial unique` randomized ASIC FF power-up** (**67,437 cycles** per simulator, 0 divergent bits).

---

## 3. 100,066-Cycle Differential Fuzzing & 100% ISA Coverage Matrix (`make fuzz-100k`)

Executed via C++ Verilator (`test/fuzz_100k.cpp`) against compiled Lean 4 `plumb-golden`:

| ISA / Hardware Feature Bucket | Coverage | Result |
| --- | :-: | :-: |
| Opcodes (`0x0..0xF`) | **16 / 16 (100%)** | PASS |
| ALU Sub-Operations (`0x0..0xF`) | **16 / 16 (100%)** | PASS |
| Shared Codec Commands (`0x0..0x9`, incl. CRC5/16, NRZI, Stuff, Manchester) | **10 / 10 (100%)** | PASS |
| `WAITPIN` Edge/Level Modes (`LO/HI/RISE/FALL`) | **4 / 4 (100%)** | PASS |
| `JMP` Branch Modes (`JMP/JNZ/JZ/JC`) | **4 / 4 (100%)** | PASS |
| `WAITEVT` Synchronization Modes (`BLOCK/POLL/READ`) | **3 / 3 (100%)** | PASS |
| `HOST_IO` Sub-Operations (`HOST_TX/HOST_RX/READ_PINS/WRITE_PINS`) | **4 / 4 (100%)** | PASS |
| 32-bit SPI Host Loader Commands (`1..7`) | **7 / 7 (100%)** | PASS |
| **Total Differential Cycles Verified (0 Divergent Bits)** | **100,066 cycles** | **PASS** |

---

## 4. Yosys Synthesis, 6 SAT Equivalence Proofs & SymbiYosys IC3/PDR

- **Lint:** `verilator --lint-only -Wall --top-module tt_um_plumb src/*.sv` → **0 warnings, 0 errors**.
- **Synthesis:** **30,413** generic Yosys primitive cells (**4,663 FFs** — ~15K–18K IHP `sg13g2` stdcells inside the ~32K-cell `8×4` tile budget).
- **6 SAT Proofs (`test/run_yosys_checks.sh`):** Combinational & sequential temporal-induction SAT equivalence across `PlumbLaneStep`, `PlumbCodecStep`, `PlumbPinXbar`, `PlumbEventXbar`, sequential `PlumbLane`, sequential `PlumbCodec`, AND raw LambdaHDL `rtl/gen/plumb_design.sv` ≡ Tiny Tapeout `src/*.sv`.
- **SymbiYosys (`abc pdr`, `mode prove`):** `Property proved. Time = 2.36 sec — DONE (PASS, rc=0)` proving all 15 safety assertions unboundedly (`∀ t ≥ 0`): config Hi-Z, reset identity, run-mode IMEM/crossbar immutability, and disabled-lane isolation across **all 4 lanes (`lane0_st..lane3_st`)**.
- **ULX3S 85F FPGA P&R (`nextpnr-ecp5`):** **51.17 MHz** (`PASS` at 25 MHz), `13%` LUT4s (`11,644/83,640`), `5%` DFFs (`4,654/83,640`).
