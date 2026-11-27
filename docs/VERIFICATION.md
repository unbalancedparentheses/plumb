# Plumb — End-to-End Verification Report

Plumb closes the full formal verification chain from **protocol firmware waveforms** down through the **Lean 4 ISA model**, **Sparkle-generated SystemVerilog**, **Yosys SAT equivalence**, **post-synthesis gate-level simulation**, and **SymbiYosys k-induction**.

All results below are reproducible locally in one command:

```bash
nix develop --command make all
```

---

## 1. Machine-Checked Lean 4 Proof Suite (`0 sorry`, `0 sorryAx`)

Audited via `lean/Plumb/Proofs/AxiomAudit.lean`:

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
| `FirmwareProofs` | `spiMaster_waveform_exact` | **Universal over all 256 bytes `b : BitVec 8`:** assembled Plumb SPI Mode-0 ROM drives `MOSI = b[7-k]`, `SCLK=1`, `CS_n=0` on every rising clock edge (`t = 6, 10, …, 34`) and deasserts `CS_n=1` at `t = 37` |
| `FirmwareProofs` | `mitm_event_trigger_exact` | Lane 0 `EVTOUT 1` wakes Lane 1 from `WAITEVT 1` and deterministically flips Lane 1's output pin on exact cycle `t = 4` |

---

## 2. Cycle-by-Cycle Lockstep Simulation (Verilator + cocotb vs Lean 4 Golden Model)

Every single cycle of every test compares `(uo_out, uio_out, uio_oe)` from Verilator `tt_um_plumb` bit-for-bit against the compiled Lean 4 reference simulator (`plumb-golden`), AND checks wire waveforms with independent Python protocol decoders:

| Test | Protocol / Scenario | Verified Cycles | Result |
| --- | --- | --: | :-: |
| `test_01_uart_tx_and_crossbar` | UART TX (8N1, `0xA5` & `0x3C`) + dynamic Pin Crossbar mirror onto `uo_out[5]` | 1,375 | PASS |
| `test_02_uart_rx` | UART RX (8N1, `0xD3`) driven by independent TX + `HOST_TX` readback | 764 | PASS |
| `test_03_spi_master_full_duplex` | SPI Master Mode 0 (`MOSI=0x9E`, `MISO=0x6B`) vs independent SPI slave | 1,290 | PASS |
| `test_04_i2c_open_drain_master` | Open-drain I2C Master on `uio[0..1]` (`START`, `0xA6`, slave `ACK=0`, `STOP`) | 2,256 | PASS |
| `test_05_usb_ls_codec_and_bitstuff` | Low-Speed USB differential `J/K/SE0` on `0xFF` (triggers bit-stuffing!) + HW CRC16 check | 3,384 | PASS |
| `test_06_concurrent_multilane_and_mitm_fault_inject` | 3 concurrent protocols: Lane 0 UART RX (`0x42`) → Event Crossbar → Lane 1 MitM glitch + Lane 3 SPI | 2,557 | PASS |
| `test_07_constrained_random_4lane_lockstep` | Constrained-random 4-lane programs across **all 16 opcodes**, random crossbar permutations, shared codec contention, mailboxes & mid-run soft-reset | 9,795 | PASS |
| **Total (RTL Simulation)** | **7/7 PASS — 0 divergent bits** | **21,421** | **PASS** |
| **Total (Gate-Level Simulation)** | Same 7 tests on Yosys-synthesized `tt_um_plumb_gates.v` with `--x-initial unique` randomized ASIC FF power-up | **21,421** | **PASS** |

---

## 3. Yosys Synthesis, Area & SAT Equivalence Proofs (`test/run_yosys_checks.sh`)

- **Full-chip synthesis (`tt_um_plumb`, 4 lanes + 4×64×16 IMEM + 3×16×16 Pin Crossbars + Event Crossbar + Shared Codec + SPI Loader):**
  - **24,894** generic Yosys primitive cells (**4,634 flip-flops** total — ~15K–17K standard cells after IHP `sg13g2` mapping, comfortably inside the **8×4 tiles ≈ 32,000 cell** competition budget).
  - Per-block primitive counts: `Plumb_RTL_plumbLane` = 1,839 cells; `Plumb_RTL_route16Sig` = 873 cells; `Plumb_RTL_plumbCodec` = 292 cells; `Plumb_RTL_eventXbarSig` = 12 cells.
- **SAT Equivalence (RTL ≡ Post-Synthesis Gate Netlist):**
  - `Plumb_RTL_laneStepSig` — **SAT proven**
  - `Plumb_RTL_codecStepSig` — **SAT proven**
  - `Plumb_RTL_route16Sig` & `Plumb_RTL_eventXbarSig` — **SAT proven**
  - Sequential `Plumb_RTL_plumbLane` & `Plumb_RTL_plumbCodec` — **SAT temporal induction proven**

---

## 4. SymbiYosys Formal Safety Verification (`test/plumb_formal.sby`)

- Engine: `smtbmc z3` (`mode prove`, depth 12).
- **Result:** `successful proof by k-induction. DONE (PASS, rc=0)` in 15 seconds.
- Proved globally across all input sequences:
  1. During configuration mode (`ui_in[7] = 1`), all bidirectional pads stay safely Hi-Z (`uio_oe == 8'h00`).
  2. Immediately following `rst_n == 0`, all chip outputs (`uo_out`, `uio_out`, `uio_oe`) deterministically reset to `8'h00`.

---

## 5. FPGA Place & Route Verification (`fpga/ulx3s/build_ulx3s.sh`)

- Target: **ULX3S 85F** (Lattice ECP5-85F, `CABGA381`) via open-source `yosys synth_ecp5` + `nextpnr-ecp5`.
- **Utilization:** `11,615 / 83,640 LUT4s` (**13%**), `4,630 / 83,640 DFFs` (**5%**), `34 / 365 IOs` (**9%**).
- **Timing:** **51.67 MHz** max frequency achieved (`PASS` at 25.00 MHz ULX3S oscillator, with onboard US2 1.5kΩ D− pull-up wired for Low-Speed USB).
