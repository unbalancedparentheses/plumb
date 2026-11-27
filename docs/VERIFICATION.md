# Plumb — End-to-End Verification Report

Plumb closes the full formal verification chain from **protocol firmware waveforms** down through the **Lean 4 ISA model**, **Sparkle-generated SystemVerilog**, **Tiny Tapeout sanitized `src/*.sv`**, **Yosys SAT equivalence**, **post-synthesis gate-level simulation**, and **SymbiYosys k-induction**.

All results below are reproducible locally in one command:

```bash
nix develop --command make all
```

---

## 1. Machine-Checked Lean 4 Proof Suite (18 Headline Theorems — `0 sorry`, `0 sorryAx`)

Audited mechanically by the Lean 4 kernel via `lean/Plumb/Proofs/AxiomAudit.lean`:

| Module | Theorem | Guarantee |
| --- | --- | --- |
| `LaneProofs` | `laneStepSig_eq_spec` | Sparkle `laneStepSig` equals `Plumb.Spec.stepLaneBits` across **all 16 opcodes**, **all 72-bit states**, **all inputs**, and **all cycles `t`** |
| `LaneProofs` | `plumbLane_eq_spec` | **Sequential induction over `∀ t : Nat`:** Sparkle `Signal.loop` + `Signal.register` module `plumbLane` (`rtl/gen/plumb_lane.sv`) matches the ISA recurrence at every cycle `t ≥ 0` |
| `LaneProofs` | `delay_preserves_state` | Multi-cycle `delay` stalls strictly preserve `pc`, `outPin`, and `outOe` while decrementing `delay` by 1/cycle |
| `CodecProofs` | `codecStepSig_eq_spec` | Sparkle `codecStepSig` equals `Plumb.Spec.stepCodecBits` for all states, commands, data, and bit inputs |
| `CodecProofs` | `plumbCodec_eq_spec` | **Sequential induction over `∀ t : Nat`:** Sparkle `plumbCodec` (`rtl/gen/plumb_codec.sv`) matches `codecTrace` at every cycle `t ≥ 0` |
| `CodecProofs` | `nrzi_decode_encode` | `nrziDecodeBit prev (nrziEncodeBit prev b) = b` for all `prev, b` |
| `CodecProofs` | `usb_crc5_zero_token` | USB 1.1 CRC5 (`poly=0x0014, init=0x001F`) exact token checksum (`0x02`) and residue (`0x06`) |
| `CodecProofs` | `usb_crc16_universal_residue` | For **all 65,536** 16-bit remainders `rem`, appending `~rem` LSB-first through `poly=0xA001` yields the USB 1.1 magic residue `0xB001` |
| `CodecProofs` | `usb_bitstuff_after_six_ones` | 6 consecutive `1` bits assert `stuffReq = 1`; `STUFF_BIT` toggles NRZI, clears `onesCnt`/`stuffReq`, and preserves `crc` |
| `CrossbarProofs` | `route16Sig_eq_spec` | Sparkle 16×16 Pin Crossbar (`rtl/gen/plumb_pin_xbar.sv`) equals `Plumb.Spec.route16` for all inputs & configs |
| `CrossbarProofs` | `route16_identity` | Default reset crossbar (`0xFEDCBA9876543210`) is the exact identity map on all 16 pins |
| `CrossbarProofs` | `setSel64_readback` | Reprogramming any channel `idx` writes exact 4-bit selector `val` without disturbing other channels |
| `CrossbarProofs` | `eventXbarSig_eq_spec` | Sparkle Event Crossbar (`rtl/gen/plumb_event_xbar.sv`) equals `Plumb.Spec.eventXbar` |
| `FirmwareProofs` | `uartTx_waveform_exact` | **Universal over all 256 bytes `b : BitVec 8`:** assembled Plumb UART TX ROM produces exact `START=0`, `b[0]..b[7]` LSB-first at exact 4-cycle intervals (`t = 8, 12, …, 36`), and `STOP=1` at `t = 40` |
| `FirmwareProofs` | `uartRx_waveform_exact` | **Universal over all 256 bytes `b : BitVec 8`:** driving an 8N1 UART waveform onto `inPin[0]` causes `uartRxRom` to recover exact `b` in `hostTx` with `hostTxVld = 1` at `t = 40` |
| `FirmwareProofs` | `spiMaster_waveform_exact` | **Universal over all 256 bytes `b : BitVec 8`:** assembled Plumb SPI Mode-0 ROM drives `MOSI = b[7-k]`, `SCLK=1`, `CS_n=0` on every rising clock edge (`t = 6, 10, …, 34`) and deasserts `CS_n=1` at `t = 37` |
| `FirmwareProofs` | `i2cMaster_waveform_exact` | **Universal over all 256 bytes `b : BitVec 8`:** proves open-drain invariant (`outPin = 0`), `START`, all 8 MSB-first inverted `SDA_oe` bits while `SCL_oe = 0` (`t = 9, 13, …, 37`), and `STOP` (`t = 41 → 42`) |
| `FirmwareProofs` | `mitm_event_trigger_exact` | Lane 0 `EVTOUT 1` wakes Lane 1 from `WAITEVT 1` and deterministically flips Lane 1's output pin on exact cycle `t = 4` |

Additionally, `scripts/verify_asm_match.py` (`make verify-asm`) mechanically verifies that `firmware/plumb_asm.py` emits bit-identical 16-bit machine words to all Lean proven ROMs and that every shipped `.pasm` program fits within the 64-instruction per-lane IMEM limit.

---

## 2. Cycle-by-Cycle Lockstep Simulation (Verilator & Icarus Verilog + cocotb vs Lean 4 Golden)

Every single cycle of every test compares `(uo_out, uio_out, uio_oe)` from `tt_um_plumb` bit-for-bit against the compiled Lean 4 reference simulator (`plumb-golden`), AND checks wire waveforms with independent Python protocol decoders & a spec-strict Virtual USB 1.1 Host:

| Test | Protocol / Scenario | Verified Cycles | Result |
| --- | --- | --: | :-: |
| `test_01_uart_tx_and_crossbar` | UART TX (8N1, `0xA5` & `0x3C`) + dynamic Pin Crossbar mirror onto `uo_out[5]` | 1,375 | PASS |
| `test_02_uart_rx` | UART RX (8N1, `0xD3`) driven by independent TX + `HOST_TX` readback | 764 | PASS |
| `test_03_spi_master_full_duplex` | SPI Master Mode 0 (`MOSI=0x9E`, `MISO=0x6B`) vs independent SPI slave | 1,290 | PASS |
| `test_04_i2c_open_drain_master` | Open-drain I2C Master on `uio[0..1]` (`START`, `0xA6`, slave `ACK=0`, `STOP`) | 2,256 | PASS |
| `test_05_usb_ls_codec_and_bitstuff` | Low-Speed USB differential `J/K/SE0` on `0xFF` (triggers bit-stuffing!) + HW CRC16 check | 3,384 | PASS |
| `test_06_concurrent_multilane_and_mitm_fault_inject` | 3 concurrent protocols: Lane 0 UART RX (`0x42`) → Event Crossbar → Lane 1 MitM glitch + Lane 3 SPI | 2,557 | PASS |
| `test_07_constrained_random_4lane_lockstep` | Constrained-random 4-lane programs across **all 16 opcodes**, random crossbar permutations, shared codec contention, mailboxes & mid-run soft-reset | 9,795 | PASS |
| `test_08_usb_ls_bidirectional_hid_enumeration` | **Full Bidirectional Low-Speed USB 1.1 HID Enumeration:** Lane 2 (`usb_ls_rx.pasm`) + Lane 3 (`usb_ls_tx.pasm`) via Pin & Event Crossbars vs Virtual USB 1.1 Host (`SETUP → DATA0 → ACK(0xD2)`, `IN → DATA1(0xFF, stuffed=2, CRC16=0xB001)`, `IN → DATA1(key='a'/0x04, CRC16=0xB001)`) | 14,238 | PASS |
| `test_09_concrete_compiled_firmware` | Capability-checked **Concrete** compiler (`uart_tx.con` + `spi_master.con` + negative capability rejection) running concurrently on Lanes 0 & 1 | 2,364 | PASS |
| **Total (Verilator RTL)** | **9/9 PASS — 0 divergent bits** | **38,023** | **PASS** |
| **Total (Icarus Verilog `-g2012` + `tb.fst`)** | **9/9 PASS — Tiny Tapeout CI simulator** | **38,023** | **PASS** |
| **Total (Post-Synthesis Gate-Level Sim)** | Same 9 tests on Yosys `tt_um_plumb_gates.v` with `--x-initial unique` randomized ASIC FF power-up | **38,023** | **PASS** |

---

## 3. Yosys Synthesis, Area & SAT Equivalence Proofs (`test/run_yosys_checks.sh`)

- **Strict Lint:** `verilator --lint-only -Wall --top-module tt_um_plumb src/*.sv` → **0 warnings, 0 errors**.
- **Full-chip synthesis (`src/*.sv`, 4 lanes + 4×64×16 IMEM + 3×16×16 Pin Crossbars + Event Crossbar + Shared Codec + SPI Loader):**
  - **24,894** generic Yosys primitive cells (**4,634 flip-flops** total — ~15K–17K standard cells after IHP `sg13g2` mapping, comfortably inside the **8×4 tiles ≈ 32,000 cell** competition budget).
- **6 SAT Equivalence Proofs:**
  1. `Plumb_RTL_laneStepSig` (RTL ≡ Gate Netlist) — **SAT proven**
  2. `Plumb_RTL_codecStepSig` (RTL ≡ Gate Netlist) — **SAT proven**
  3. `Plumb_RTL_route16Sig` & `Plumb_RTL_eventXbarSig` (RTL ≡ Gate Netlist) — **SAT proven**
  4. Sequential `Plumb_RTL_plumbLane` & `Plumb_RTL_plumbCodec` (RTL ≡ Gate Netlist) — **SAT temporal induction proven**
  5. Raw Sparkle `rtl/gen/plumb_lane.sv` ≡ Tiny Tapeout sanitized `src/Plumb_RTL_plumbLane.sv` — **SAT temporal induction proven**
  6. Raw Sparkle `rtl/gen/plumb_codec.sv` ≡ Tiny Tapeout sanitized `src/Plumb_RTL_plumbCodec.sv` (from reset, arbitrary power-up state) — **SAT temporal induction proven**

---

## 4. SymbiYosys Formal Safety Verification (`test/plumb_formal.sby`)

- Engine: `smtbmc z3` (`mode prove`, depth 12) on `ifdef FORMAL` assertions inside `src/tt_um_plumb.sv`.
- Proved globally by **unbounded temporal induction** across all input sequences:
  1. **Safe Config Hi-Z:** During configuration mode (`ui_in[7] = 1`), `uio_oe == 8'h00` unconditionally.
  2. **Deterministic Reset:** Following `rst_n == 0`, `uo_out == uio_out == uio_oe == 8'h00`, `in_sel64 == out_sel64 == 64'hFEDCBA9876543210` (exact identity crossbars), and `lane_en == 4'h0`.
  3. **Run-Mode Configuration Immutability:** Whenever `rst_n == 1 && !cfg_mode`, `in_sel64`, `out_sel64`, `lane_en`, and `imem0[0]` are strictly immutable (`$stable`).
  4. **Disabled-Lane Isolation:** Whenever `rst_n == 1 && !cfg_mode && !lane_en[0]`, Lane 0's entire 72-bit architectural state (`lane0_st`) is strictly frozen (`$stable`).

---

## 5. FPGA Place & Route Verification (`fpga/ulx3s/build_ulx3s.sh`)

- Target: **ULX3S 85F** (Lattice ECP5-85F, `CABGA381`) via open-source `yosys synth_ecp5` + `nextpnr-ecp5`.
- **Utilization:** `11,615 / 83,640 LUT4s` (**13%**), `4,630 / 83,640 DFFs` (**5%**), `34 / 365 IOs` (**9%**).
- **Timing:** **51.67 MHz** max frequency achieved (`PASS` at 25.00 MHz ULX3S oscillator, with onboard US2 1.5kΩ D− pull-up wired for Low-Speed USB).
