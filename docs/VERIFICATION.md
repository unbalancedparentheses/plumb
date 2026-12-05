# Plumb — End-to-End Verification Report

This report lists every proof, check and test behind Plumb, with the command that reproduces it.
For what each layer covers and where the gaps are (notably: the shipped firmware is tested, not
proved, and there is no single whole-chip refinement theorem), read Section 4 of
[`WRITEUP.md`](./WRITEUP.md) first.

All results below are reproducible locally:

```bash
nix develop --command make all          # Full proof, RTL, gate-sim, fuzz, SAT & formal flow
nix develop --command make synth-ihp    # Real IHP 130nm CMOS5L typ & slow STA + area
nix develop --command make routed-equiv # src/ === routed post-P&R netlist (section 5)
nix develop --command make gl-timed     # Routed netlist: STA + SDF-timed cocotb at 50 MHz (section 6)
make verify-playground                  # Bit-exact Plumb Studio browser JS vs Lean 4 golden
nix develop --command make fpga-ulx3s   # ULX3S ECP5-85F synthesis + P&R
```

---

## 1. Lean proofs (50 theorems, no `sorry`)

[`lean/Plumb/Proofs/AxiomAudit.lean`](../lean/Plumb/Proofs/AxiomAudit.lean) prints the axioms each theorem depends on; none depends on `sorryAx`. Theorems proved with `bv_decide` also depend on `Lean.ofReduceBool` (Lean's compiled SAT-certificate checker); `make check-sorry` prints how many: 2 of 199 headline theorems, `usb_crc16_universal_residue` and `eth_crc32_universal_residue` in `CodecProofs.lean` (universal CRC residues over all 2^16 / 2^32 remainders, spec-level and off the RTL path). Every other theorem, including `chip_refines` / `chip_outputs_refine`, every `rtl_*` theorem and the boot path from reset, the firmware waveforms, the SWD host and `asm_encode_decode`, depends only on `propext`, `Classical.choice` and `Quot.sound`: the bit-vector steps are proved bit by bit by the kernel (`plumb_bv_bits` / `plumb_bv_bits_all` / `bv_bits_goal` in `Plumb.Proofs.BitLemmas`, `bv_omega`, `decide`); the 10BASE-T serializer's block refinement (`EthTxProofs`) is definitional, its RTL written in the shape of its spec. The firmware theorems are about small reference programs in `FirmwareProofs.lean`, not the programs in `firmware/programs/`.

| Module | Theorem | Guarantee |
| --- | --- | --- |
| `LambdaHDL.Proofs` | `eval_opt` | LambdaHDL optimizer soundness: `HExpr.opt` preserves exact evaluation for EVERY `HExpr` across all bitwidths, muxes, and environments |
| `SystemProofs` | `plumbDesign_wf` | **Full-chip static well-formedness (`rfl`):** `LambdaHDL.Check.checkDesign plumbDesign = .ok ()` — zero combinational loops, zero undefined signals, exact port/type ABI across all 6 modules (`PlumbCore` + 5 submodules) |
| `SystemProofs` | `plumbCore_init_safe` | **Direct LambdaHDL reset init:** `initDesignState plumbDesign` initializes all 4 lanes to `0#72`, 80-bit codec to `initCodecBits`, crossbars to identity, and `lane_en = 0#4` |
| `SystemProofs` | `plumbCore_hassert_always_holds` | **Direct LambdaHDL `HAssert` soundness:** `checkModuleAsserts plumbCoreMod env = []` for EVERY environment — the design's runtime assertions can never fire |
| `SystemProofs` | `plumbCore_cfgMode_hiz` | **Direct LambdaHDL output safety:** `plumbCoreMod`'s output assigner ALWAYS drives `uio_oe = 0#8` whenever `cfg_mode = true` |
| `SystemProofs` | `plumbCore_runMode_cfg_immutable` | **Direct LambdaHDL 12-rule `HRule` immutability:** stepping all 12 guarded rules in run mode preserves `in_sel64`, `out_sel64`, `lane_en`, and `stream_en` unchanged (even during live streaming!) |
| `SystemProofs` | `plumbCore_outputs_eq_spec` | **Direct LambdaHDL top-level output refinement:** `PlumbCore`'s `(uo_out, uio_out, uio_oe)` outputs match `Plumb.Spec.chipOutputs st cfgMode` bit-for-bit |
| `SystemProofs` | `plumbCore_streamMode_nonhalting` | **Direct LambdaHDL non-halting streaming theorem:** active live SPI streaming commits (`stream_en=1, cfg_mode=0, word_done=1`) advance all 4 lanes, all 4 FIFOs, and the codec with **zero pause** |
| `Plumb.Asm` | `asm_decode_encode` | **Certified assembler left-inverse:** `decode (encode i) = i` for every well-typed `Instr` across all 16 opcodes |
| `Plumb.Asm` | `asm_encode_decode` | **Certified 65,536-word ISA total bijection:** `encode (decode w) = w` for ALL `w : BitVec 16` — zero undefined encodings and zero aliasing |
| `Plumb.Concrete` | `concrete_cap_sound` | **Certified Concrete capability soundness:** any program violating `with(Pins, Timing, HostIO, Events, Codec)` is deterministically rejected (`compile p = none`) |
| `Plumb.Concrete` | `concrete_fits_imem` | **Certified IMEM bound:** every compiled Concrete program strictly fits in `≤ 64` instructions |
| `Plumb.Concrete` | `concrete_uartTx_compiles` | **Certified Concrete compilation:** `uartTxCon b` compiles cleanly to exact 9 instructions for ALL 256 bytes `b` |
| `Plumb.Concrete` | `concrete_uartTx_rom_exact` | **Certified Concrete ROM equivalence:** compiled `uartTxCon b` emits exact cycle-locked 8N1 UART machine words for ALL `b : BitVec 8` |
| `Plumb.Concrete` | `concrete_rejects_missing_pins` | **Certified negative capability test:** omitting `Pins` causes `compile` to return `none` |
| `Plumb.Concrete` | `concrete_spiMaster_compiles` & `concrete_spiMaster_rom_exact` | **Certified Concrete SPI Master (`∀ b : BitVec 8`):** compiles to exact 10 instructions matching `spiMasterRom b` bit-for-bit |
| `Plumb.Concrete` | `concrete_i2cMaster_compiles` & `concrete_i2cMaster_rom_exact` | **Certified Concrete Open-Drain I2C (`∀ b : BitVec 8`):** compiles to exact 15 instructions matching `i2cMasterRom b` bit-for-bit |
| `Plumb.Concrete` | `concrete_ws2812_compiles` & `concrete_ws2812_rom_exact` | **Certified Concrete WS2812B PWM (`∀ b : BitVec 8`):** compiles to exact 13 instructions matching `ws2812Rom b` bit-for-bit |
| `FifoProofs` | `rxFifoStepExpr_eq_spec` | **Bit-exact `PlumbRxFifo` refinement (`rfl`):** optimized `LambdaHDL` `rxFifoStepExpr.opt` (emitted to `PlumbRxFifo.sv`) equals `stepRxFifoBits` for ALL 39-bit FIFO states & push/pop inputs |
| `FifoProofs` | `stepRxFifo_cnt_le_4` | **Universal FIFO capacity safety:** `f.cnt ≤ 4 → (stepRxFifo f push d pop).cnt ≤ 4` across all simultaneous push/pop combinations |
| `FifoProofs` | `stepRxFifo_fifo_ordering` | **Universal FIFO ordering:** pushing any `a, b : BitVec 8` into an empty FIFO and popping twice delivers `a` then `b` then empty |
| `LaneProofs` | `laneStepExpr_eq_spec` | Optimized LambdaHDL `laneStepExpr.opt` (emitted to `PlumbLaneStep`) equals `Plumb.Spec.stepLaneBits` across **all 16 opcodes**, **all 72-bit states**, and **all inputs** |
| `LaneProofs` | `plumbLaneMod_eq_spec` | **Sequential induction over `∀ t : Nat`:** stepping `plumbLaneMod` via `LambdaHDL.stepModule` matches `laneTrace` at every cycle `t ≥ 0` |
| `LaneProofs` | `delay_preserves_state` | Multi-cycle `delay` stalls strictly preserve `pc`, `outPin`, and `outOe` while decrementing `delay` by 1/cycle |
| `CodecProofs` | `codecStepExpr_eq_spec` | Optimized LambdaHDL `codecStepExpr.opt` (emitted to `PlumbCodecStep`) equals `Plumb.Spec.stepCodecBits` for all 80-bit states, 15 commands, data, and bit inputs |
| `CodecProofs` | `plumbCodecMod_eq_spec` | **Sequential induction over `∀ t : Nat`:** stepping `plumbCodecMod` via `LambdaHDL.stepModule` matches `codecTrace` at every cycle `t ≥ 0` |
| `CodecProofs` | `nrzi_decode_encode` | `nrziDecodeBit prev (nrziEncodeBit prev b) = b` for all `prev, b` |
| `CodecProofs` | `usb_crc5_zero_token` | USB 1.1 CRC5 (`poly=0x0014, init=0x001F`) exact token checksum (`0x02`) and residue (`0x06`) |
| `CodecProofs` | `usb_crc16_universal_residue` | For **all 65,536** 16-bit remainders `rem`, appending `~rem` LSB-first through `poly=0xA001` yields the USB 1.1 magic residue `0xB001` |
| `CodecProofs` | `eth_crc32_universal_residue` | For **all $2^{32}$** 32-bit remainders `rem`, appending `~rem` LSB-first through `poly=0xEDB88320` yields the IEEE 802.3 Ethernet magic residue **`0xDEBB20E3`** |
| `CodecProofs` | `usb_bitstuff_after_six_ones` | 6 consecutive `1` bits assert `stuffReq = 1`; `STUFF_BIT` toggles NRZI, clears `onesCnt`/`stuffReq`, and preserves `crc` |
| `CodecProofs` | `manchester_codec_two_step` | Two `CODEC_FEED` steps in Manchester mode (`0x8`) emit exact IEEE 802.3 `(~~~b, b)` and restore phase `nrziState = 1` |
| `CodecProofs` | `manchester_crc32_single_step` | Two Manchester `CODEC_FEED` calls advance the 32-bit CRC **exactly once** per bit (for all `crc`, `poly`, `b`) |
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
| `ShippedFirmware` | `uartTx_frame`, `uartTx_idle`, `uartTx_boot`, `uartTx_frames` | **Shipped `uart_tx.pasm`:** with byte `b` in the host FIFO, the pin is named on every one of the 85 cycles of a frame (START, `b` LSB first at 8 cycles/bit, STOP) and the lane returns to its loop head; frames chain for any byte stream; boot never drives the line low |
| `ShippedFirmware` | `uartRx_frame`, `uartRx_idle`, `uartRx_idle_n`, `uartRx_ready_by`, `uartRx_back_to_back` | **Shipped `uart_rx.pasm`:** after a falling edge, samples bit `k` at cycle `12 + 8k` (bit centre), publishes the byte exactly once (cycle 70), pulses event 1 exactly once (cycle 71), returns to the loop head by cycle 73 or 74 (line high on 72, 73 only); ready for the next START edge on any cycle ≥ 74, and two frames with the second edge at any `n ≥ 74` both arrive |
| `ShippedFirmware` | `spiMaster_frame`, `spiMaster_idle`, `spiMaster_boot` | **Shipped `spi_master.pasm`:** CS_n, SCLK and MOSI named on every cycle of a 48-cycle transfer (mode 0, MSB first); MISO sampled while SCLK is high and published; boot never drives CS_n low |
| `ShippedFirmware` | `i2cMaster_frame`, `i2cMaster_idle`, `i2cMaster_boot` | **Shipped `i2c_master.pasm`, for every SCL rate:** stated for `i2cMasterAt lo hi`, the program with any values `L`, `H` in its two rate words (`i2cMaster` is the 100 kHz default `L = 235`, `H = 243`). Pin values stay 0 (open drain); SDA and SCL enables named on every cycle of a byte write: START held `H + 7` cycles, 8 bit cells of `L + H + 22` cycles (SCL low `L + 20`, high `H + 2`, SDA changing 17 cycles after SCL falls), the ACK clock and STOP; the ACK bit sampled at the middle of the ACK clock is published; back at the loop head `46 + 3L + 2H` cycles after the last bit |
| `ShippedFirmware` | `ws2812Tx_frame`, `ws2812Tx_idle`, `ws2812Tx_boot` | **Shipped `ws2812_tx.pasm`, any frame:** for any non-empty byte list arriving in the FIFO when the program takes it (byte `i` at cycle `496 i - 17`), every bit is a 62-cycle cell (1.24 µs), high 20 cycles (0.4 µs) for a 0 and 40 (0.8 µs) for a 1, MSB first, cells back to back across bytes, on every cycle; when the FIFO is empty at a byte boundary the line stays low for 15,044 cycles after the last cell (301 µs with the last bit's low time, the reset/latch) and the lane is back at its loop head |
| `SystemProofs` | `chipOutputs_cfgMode_hiz` | Global spec safety: `cfgMode = true ⇒ uioOe = 0#8` for any `ChipState` |
| `SystemProofs` | `stepChip_reset_safe` | Global spec reset: `rstN = false` resets crossbars to identity, disables all lanes, and zeroes all outputs |
| `SystemProofs` | `stepChip_runMode_imem_xbar_immutable` | Global spec run-mode immutability: `uiIn[7]=0` preserves all 4 IMEMs, `inSel64`, `outSel64`, and `laneEn` |
| `SystemProofs` | `stepChip_disabled_lanes_isolated` | Global spec disabled-lane isolation: any lane `i ∈ {0..3}` with `laneEn[i]=0` is strictly frozen |

`make verify-asm` assembles `uart_tx`, `uart_rx`, `spi_master`, `i2c_master` and `ws2812_tx` from `firmware/programs/` and checks they are word for word the Lean programs in `lean/Plumb/Firmware/Programs.lean` (printed by `lake exe plumb-firmware`), so the `ShippedFirmware` theorems are about the shipped files. It also checks all 21 programs fit in 64 words and lists the 16 that have no proof. The older `FirmwareProofs` theorems are about smaller reference programs, not shipped files.

**Real-world timing (December 2026).** `ws2812_tx` and `i2c_master` were rewritten for datasheet
timing at 50 MHz (WS2812B: 1.24 µs bits, 24-bit GRB frames of any length, 301 µs latch; I2C:
100 kHz by default, the SCL rate a parameter in words 2 and 3). Their `ShippedFirmware` theorems
above, `chip_ws2812Tx_frame` (`ChipFirmware.lean`) and `rtl_ws2812Tx_frame` (`RtlFirmware.lean`)
were re-proved for the new programs; no proof was dropped or weakened, and the old 16-cycle
WS2812 and 103-cycle I2C programs are no longer shipped, so no proof about them was kept. The
long waits are crossed with two new generic lemmas in `Plumb/Firmware/Run.lean`: `runF_wait`
(a pending delay only counts down) and `trace_append` (per-cycle claims over two runs
concatenate). The I2C theorems are stated for `i2cMasterAt lo hi`, so they hold at every SCL rate
the two words can set, 400 kHz included. All are in the axiom audit; none uses `sorry` or
`native_decide`. `can_20_tx` and `onewire_master` were also rewritten (500 kbit/s CAN with the
full frame tail; standard-speed 1-Wire) and remain tested, not proved.

### 1.1 Every program: lane timing isolation and exact block timing

The theorems above are about particular programs. These are quantified over **every program in
every lane**: the program is a hypothesis about instruction memory, never a fixed ROM. Files:
[`ExactTiming.lean`](../lean/Plumb/Proofs/ExactTiming.lean) (one lane),
[`LaneIsolation.lean`](../lean/Plumb/Proofs/LaneIsolation.lean) (`stepChip`),
[`RtlLaneIsolation.lean`](../lean/Plumb/Proofs/RtlLaneIsolation.lean) (the `PlumbCore` RTL from reset).

**What connects the lanes.** Reading `stepChip`, there are exactly two paths from one lane into
another. One is the event bus (the OR of all lanes' `evtOut`), read only by `WAITEVT`. The other is
the shared codec: one state, stepped by the lowest-index lane executing `CODEC`, and every lane is
handed that one response. Only `CODEC` reads it. Everything else a lane touches is its own (core
registers, instruction memory, enable bit, host RX FIFO) or comes from outside the lanes (input pins
through the host-set input crossbar, FIFO pushes from the host SPI stream). The output crossbar reads
every lane but feeds none.

| Theorem | Level | What it says |
| --- | --- | --- |
| `stepChip_local` | chip | On a run-mode cycle, lane `i`'s next local state (core, imem, FIFO, enable) is one fixed function `stepLocal`, the same for all four lanes, of its own local state and its environment: routed input pins, event bus, codec response, host push. |
| `lane_trajectory` | chip | So its whole trajectory is a function of its initial local state and that environment stream. No other part of the chip state appears. |
| `lane_noninterference` | chip | Take two run-mode runs. Their lane-`i` local states start equal, and on every cycle their environments agree on what lane `i` reads that cycle: pins and host pushes always, the event bus only when it executes `WAITEVT`, the codec response only when it executes `CODEC`. Then lane `i` is identical on every cycle, whatever the other lanes' programs and states. |
| `lane_noninterference_same_inputs` | chip | The same on one input stream, with the pin and host part discharged by equal host-interface registers (input crossbar, SPI shifter, `stream_en`). |
| `lane_isolated_without_shared` | chip | If lane `i`'s program has no `CODEC` and no `WAITEVT`, it is independent of the other lanes entirely: no hypothesis about them, the codec or events. |
| `sharedCodec_winner`, `codec_collision` | chip | Same-cycle codec collision, precisely: the lowest issuing lane's request alone steps the codec. A higher lane issuing on the same cycle has its request dropped and is handed the winner's response. |
| `codec_never_stalls` | chip | `CODEC` always retires in one cycle (`pc + 1`, no delay), so a collision can corrupt a losing lane's data but never its timing. |
| `pin_from_lane` | chip | A physical output pin that the output crossbar routes from lane `i` (and its `uio_oe`) depends only on lane `i`. |
| `block_exact_timing`, `block_duration` | lane | ISA §2's timing claim, for every program and every input. Let instruction memory hold straight-line instructions `I_0..I_{k-1}` at `p..p+k-1`, and let the lane be at `pc = p` with no pending delay. Then `I_j` issues at exactly cycle `Σ_{l<j}(1 + d_l)`, and the lane is stalled on the `d_j` cycles after it. The block ends (`pc = p + k`, `delay = 0`) at exactly `Σ_{j<k}(1 + d_j)`. |
| `chip_block_exact_timing` | chip | The same for any lane of `stepChip` in run mode, whatever the other lanes run. |
| `rtl_lane_noninterference`, `rtl_lane_isolated_without_shared` | RTL | The two isolation theorems for the `PlumbCore` design. Two RTL runs from reset take arbitrary prefixes (any program loads and configuration), then the same run-mode input stream. Under the hypotheses above, the RTL register `lane{i}_st` is identical on every cycle, and so is every `uo_out`/`uio_out`/`uio_oe` bit routed from lane `i` (given the same output crossbar). |
| `rtl_codec_winner` | RTL | After a collision cycle, the RTL's `codec_st` register holds the result of the lowest issuing lane's request alone. |
| `rtl_block_exact_timing` | RTL | Exact block timing read off the RTL register `lane{i}_st` (its `pc` and `delay` fields), after any prefix from reset. |

**Definitions.** A *straight-line* instruction is any instruction except `WAITPIN`, `WAITEVT` mode
0, `JMP`, `DJNZ` and `WAITR`. Its *inline delay* `d` is `imm8` for `NOP`/`DELAY`, `imm[7:2]` for
`OUTBIT`/`INBIT`, and `0` for every other instruction. `WAITEVT` modes 1-3, `CODEC`, `HOST_IO`,
`EVTOUT` and the ALU instructions are straight-line.

**What is assumed.**
- The isolation theorems assume the chip stays in run mode (`ui_in[7] = 0`). Stream-mode FIFO
  pushes are allowed. During configuration mode all lanes are paused and the host may rewrite
  instruction memories and enables, change crossbars or soft-reset every lane. Those cycles are not
  covered, so the RTL theorems state isolation from the end of an arbitrary prefix onwards.
- The 10BASE-T serializer may be enabled. The serializer never feeds back into the chip
  (`chipRunEth_chip`), so the RTL lane registers are those of `stepChip` with no hypothesis about
  it. On the pins, `rtl_pin_eth` says exactly what each RTL output pin carries on every run-mode
  cycle: the serializer's TX+ / TX- (output enable set) when the serializer owns its logical
  source (`ethOwns`: active, and the source is output 0 or 1 of its TX lane), and otherwise the
  spec chip's pin. The lane-isolation theorems and the firmware frames therefore only assume the
  serializer cannot take the pins they are about: `ethFree` per pin (`rtl_lane_noninterference`,
  `rtl_lane_isolated_without_shared`, `rtl_pin_free`) or `ethSparesLane0` (the serializer is off
  or transmits on another lane: `rtl_uartTx_frame`, `rtl_spiMaster_frame`, `rtl_ws2812Tx_frame`,
  `rtl_checkTx_sound`). Its configuration cannot change in run mode (`chipRunEth_cfg`,
  `run_eth_cfg`). `rtl_pins` and `rtl_uo_eq` keep the stronger "disabled" hypothesis because they
  state whole-port equality with `chipOutputs`.
- **10BASE-T bit timing** is proved on the RTL's pins (`rtl_eth_bit_cell`, `rtl_eth_bit_10M`):
  from the start of any preamble, data or FCS bit, every pin routed from TX+ carries `~b` for
  `h1` cycles and then `b` for `h2` cycles (TX- the complement, `uio_oe` set), whatever the
  inputs, and the block is then at the start of the next bit or in TP_IDL (`bit_cell`); with the
  shipped `h1 = 3, h2 = 2` a bit is 5 cycles, 100 ns at 50 MHz. A frame starts on a bit boundary
  with the preamble byte `0x55` (`start_bitStart`).
- **Whole 10BASE-T frames** are proved on the RTL's pins (`rtl_eth_frame`; fields:
  `frame_emission`, `EthTxFrame.lean`). From an idle, empty, enabled serializer (FCS on,
  `h1, h2 ≥ 1`), given the bytes `bs` the source lanes hand over, every pin routed from TX+
  carries, from 2 cycles after the first byte is handed over: 7×`0x55`, `0xD5`, `bs`, then the
  four bytes of `crc32 bs`, every byte LSB first, bit `i` of frame byte `q` on cycles
  `2 + q·8·B + i·B …` (`B = h1 + h2`) as `~b` for `h1` cycles then `b` for `h2`; then high for
  `3·h1 + 2·h2` cycles (TP_IDL); then the pin is the lanes' again (inter-frame gap). TX- is
  the complement (`rtl_eth_drive`). `crc32` is defined in Lean as the IEEE 802.3 CRC-32
  (reflected `0xEDB88320`, preset all ones, final complement), checked against the standard
  value `crc32 "123456789" = 0xCBF43926` (`crc32_check`), with the block's CRC step equal to the
  codec's `crcStep32 _ 0xEDB88320` (`ethCrcStep_eq_crcStep32`).
  **Hypothesis (hand-over timing)**, stated explicitly as `FrameHyp`: the lanes hand over
  `bs[0]` on the first cycle, and byte `j + 1` is the first byte handed over in the `8·B`-cycle
  window that starts on the last cycle of byte `j - 1` (for `j = 0`, of the SFD), i.e. while
  byte `j` is on the wire; after the last byte, nothing in that window. A byte handed over while
  the one-byte holding register is full is dropped, and a missing byte ends the frame, so the
  hypothesis is needed, not a proof artefact. `SchedHyp` states it as a schedule (byte `j` on
  cycle `s j` only, `s (j + 1)` inside byte `j`) and implies it (`SchedHyp.frame`).
- **The shipped feeder, end to end** (`rtl_eth_feeder_frame`, `EthFeeder.lean`). For the shipped
  `eth_10m_serializer_tx.pasm` the hand-over hypothesis is discharged by the timing checker's
  `HOST_TX` cadence contract (§1.2): `feeder_hostTx` (kernel evaluation of `checkHostTx`) gives
  its 60 `HOST_TX` events (cycle 3, 343, then every 40 or 41 cycles, with their bytes), and
  `sched_implies_SchedHyp` (for every program the checker accepts whose cadence fits the
  serializer's bit period, `cadenceOk`) turns them into `SchedHyp`. So, with no hand-over
  hypothesis: after any prefix that leaves lane 0 in its reset state with the feeder loaded and
  enabled, and the serializer idle and configured for lane 0 (`h1 = 3, h2 = 2`, FCS on), every
  RTL pin routed from TX+ shows the lanes' value on cycles 0 to 5, then the 72 bytes of
  `frameBytes feederBytes` (7×`0x55`, `0xD5`, the 60 bytes, FCS `crc32 feederBytes =
  0xD1CC7123` LSB first) at 5 cycles per bit from cycle 6, then TP_IDL high for 13 cycles,
  then the lanes' value again on cycle 2899; whatever the inputs and the other lanes. Not
  covered: the prefix itself (loading the program and configuring the serializer over SPI is
  an assumption about the state after it, as in `rtl_eth_bit_cell`), and other feeders.
- The two-run theorems assume the event bus and the codec response agree on the cycles where lane `i`
  reads them. That is the honest boundary: `WAITEVT` mode 0 waits on other lanes by design, and the
  codec response depends on the shared codec state, which other lanes' `CODEC`s change.
- The RTL theorems state their hypotheses about `specRun {} pre`. That is the `stepChip` state the
  whole-chip refinement `chip_refines` proves the RTL is in, not RTL signal names. Their axiom
  footprint is exactly that of `chip_refines` / `chip_outputs_refine`: `propext`, `Classical.choice`
  and `Quot.sound` only (see the note at the top of this section). The chip-level and lane-level theorems in this subsection use only
  `propext`, `Classical.choice` and `Quot.sound`.

**What remains open.**
- Configuration-mode cycles in the middle of a run, as described above.
- Control flow (`JMP`/`DJNZ`, `WAITR`, the waits) is covered by §1.4, through a verified checker
  rather than a closed-form sum: for every program the checker accepts, not for every program.

### 1.2 Verified timing checker (`lean/Plumb/Timing/`, `make timing-check`)

The `ShippedFirmware` theorems are proved per program by stepping the lane model (`uartRx_frame` takes one `lane_step` per cycle of the frame). The timing checker replaces that, for timing contracts, by a function proved sound once for every program: a program's contract is established by running the checker, in the kernel (`decide +kernel`, no `native_decide`) for theorems, or compiled (`lake exe plumb-timing`) for the build.

**What it computes.** `Plumb.Timing.Abstract.seg` runs one lane's program on an abstract state, cycle by cycle: `pc` and `delay` exact; registers, carry, output pins and enables either a constant, a piece of the byte read by the triggering `HOST_RX`, or unknown; inputs never known. It follows straight-line code, delays, `DJNZ` counted loops and jumps on known values (the `HOST_TX` contract also the ALU on known operands), starting at the release of a wait (or a `HOST_RX` that finds a byte), and stops at the next wait or back at the loop head. Anything it cannot analyse makes it return `none` (`ALU`, `ADDI`, `WAITEVT`, `CODEC`, `HOST_IO` sub 3, a branch or `WAITR` on an unknown value, a wait in the middle of a segment): it rejects; it never approximates.

**Contracts** (`Plumb.Timing.Check`):
- *Receiver* (`RxContract`, `checkRx`): frames of START + `nData` data bits + `nStop` STOP cells on `pin`, from a transmitter whose bit period `P` is any rational in `[pLo, pHi]`, any start phase, frames back to back. The program must have the shape `WAITPIN_FALL pin` (head) → code → `WAITPIN_HI pin` → code → head. The checker computes the sample cycles `τ_k`, the cycle `W` of the `WAITPIN_HI`, and the `L` cycles from its release back to the head, and requires `(k+1)·pHi ≤ τ_k`, `τ_k + 1 ≤ (k+2)·pLo` (sample `k` inside data cell `k+1`), `nData·pHi ≤ W`, `W + L ≤ F·pLo` and `L ≤ nStop·pLo` (back at the head before the next START can be detected; `F = 1 + nData + nStop`). These are input-timing assumptions as well as deadlines: a deadline-only check would pass the old 8-word `uart_rx` that lost back-to-back frames.
- *`HOST_TX` cadence* (`HostTxContract`, `checkHostTx`, `Plumb.Timing.HostTx`): from the reset lane state to a parking loop (`JMP head` at `head`), the exact cycle and byte of every `HOST_TX`. This run uses `astepX` (`astep` plus the ALU on known operands, so `INC` counters stay known). `cadenceOk B evs` checks the events against a serializer with bit period `B` (each byte arrives while the previous one is on the wire). `make timing-check` runs it on the shipped 10BASE-T feeder (`plumb-timing hosttx head=38 bit=5`).
- *Transmitter* (`TxContract`, `checkTx`): from the loop head (a `HOST_RX`) with a byte in the FIFO, the pin must be exactly a UART frame of `bitLen` cycles per bit on every cycle (START edge at the computed `t0`, each later edge `bitLen` cycles after the previous one), driven throughout, with STOP held at least `nStop·bitLen` cycles before the lane is back at the head.

**Soundness, for all programs.**

| Theorem | Statement |
| --- | --- |
| `Abstract.astep_sound`, `Abstract.seg_sound` | For every program, if the abstract run succeeds, its `τ`-th abstract state describes `runF rom inp s τ` for every concrete state the start describes and every input (`FirstOk`: the first instruction's wait releases / `HOST_RX` finds the byte). |
| `RxSound.checkRx_sound` | `checkRx rom c = true` → for every `P = a/b ∈ [pLo, pHi]`, phase `u/v ∈ [0,1)`, data, lane state at the head (`RxReady`: head, `delay = 0`, line seen high), and input whose line pin carries the frame (`frameBit` of `cellOf a b u v d`) up to cycle `D`, the first cycle of the next frame's START cell: sample `k` is an `INBIT` on the pin issued at the checker's cycle and the carry after it is data bit `k`; and `RxReady` holds again at `D`. `analyzeRx_sound` also proves the samples are the only `INBIT`s on the pin before `W`. |
| `RxSound.rx_idle_step` | At the head with the line high, the lane stays at the head, armed; with `checkRx_sound` this chains frames back to back or with any idle gap. |
| `TxSound.checkTx_sound` | `checkTx rom c = true` → from `TxReady` with byte `b` at the FIFO head, `getBit4 outPin pin = txWave c b t0 τ` and the pin is driven on every cycle `τ ≤ T`, and `TxReady` holds at `T ≥ t0 + F·bitLen`, where `(t0, T) = analyzeTx rom c`. Every other input arbitrary. |
| `HostTx.astepX_sound`, `HostTx.segX_sound` | As `astep_sound` / `seg_sound`, with the ALU on known operands. |
| `HostTx.checkHostTx_sound` | `checkHostTx rom c evs = true` → for every lane state the reset state describes and every input, after each cycle `n` the lane publishes (`hostTxVld` / `hostTx`) exactly `evAt evs n`, forever (after the run it is parked). `EthFeeder.chip_hostTx_push` lifts it to lane 0 of `chipRun`; `EthFeeder.sched_implies_SchedHyp` turns a checked cadence with `cadenceOk` into the serializer's hand-over hypothesis. |
| `Chip.chip_checkRx_sound`, `Chip.rtl_checkRx_ready` | The receiver theorem for lane 0 of `chipRun` (via `chip_lane0_eq_runF`, line = `ui_in[pin]` through the identity input crossbar) and for the `PlumbCore` design's `lane0_st` register (via `Rel` / `rtl_lane0_eq`). |
| `Chip.chip_checkTx_sound`, `Chip.rtl_checkTx_sound` | The transmitter theorem on the chip's `uo_out[pin]` and on the `PlumbCore` design's `uo_out` port (via `chip_uo_eq_runF`, `rtl_uo_eq`; FIFO 0 head = byte). |

**Results by reflection** (`Plumb.Timing.Results`, each a `decide +kernel` evaluation of the checker plus the soundness theorem):

| Program | Result |
| --- | --- |
| `uart_rx.pasm` (shipped, `uartRx`) | Loop 7 times, bit 7 sampled by `INBIT r0, 0, 0, 0, 0`: samples at `12 + 8k`, `WAITPIN_HI` at +71, head 2 cycles after it releases (`uartRx_schedule`). Passes for `P ∈ [23/3, 17/2] ≈ [7.67, 8.5]`, back to back (`uartRx_ok`, `uartRx_b2b_by_checker`); the range is tight for the checker (`uartRx_tight`: bit 7 at +68 needs `69/9 ≤ P ≤ 68/8`), matching the 7.7..8.5 measured on the golden model. On the counterexample input below it is at its head, armed, on cycle 79 (`uartRx_catches_next_start`). |
| `uartRx8` / `firmware/timing/uart_rx_8word_old.pasm` (historical fixture: the receiver shipped before the back-to-back fix) | Samples at `12 + 8k`, `WAITPIN_HI` at +78 (`uartRx8_schedule`). Passes for `P ∈ [8, 8.5]` (`uartRx8_ok_8_85`, `uartRx8_back_to_back_slow`). **Fails for every range reaching below 8 cycles per bit** (`uartRx8_fails_any_fast`): back at the head at +80, but with `P = 7.9` the next START edge can be detected at +79. `uartRx8_misses_next_start` shows it on the lane model, not just as a checker verdict: `P = 7.9`, phase 0.9, two `0x55` frames back to back; on cycle 79 (the second START) the lane is not at its head, and on cycle 80 it is but the line is already low, so the edge is lost. |
| `uart_tx.pasm` (shipped) | START at +4, every edge 8 cycles later, back at the head at +85 (`uartTx_schedule`, `uartTx_ok`). `uartTx_frame_by_checker` re-derives the waveform part of `uartTx_frame` from the checker with no symbolic stepping (and without `bv_decide`). |

`make timing-check` (`scripts/timing_check.py`) assembles each program in `firmware/timing/contracts.json`, runs `plumb-timing` on it and prints the checker's diagnostic, e.g. for the old 8-word receiver with `plo=7.9`: `FAIL back-to-back: the lane is back at its wait head at +80 (WAITPIN_HI at +78 releasing at once, then 2 cycles), but the next frame's START edge can be detected as early as cycle +79 (F·Plo = 10·7.900 = 79.000, start phase near 1); needs P ≥ 8`, plus the exact range the schedule passes (`[8, 17/2]`). A violated contract is an error; the old receiver's fast-transmitter contract is listed as an expected failure (the regression example), which becomes an error if it starts passing. `make verify-asm` checks every `.pasm` in `firmware/timing/` is word for word its Lean definition in `Plumb.Timing.Fixtures` (`lake exe plumb-timing fixtures`), and that neither side is missing, just as it does for the shipped programs.

**Axioms.** The lane-level theorems (`astep_sound`, `seg_sound`, `checkRx_sound`, `checkTx_sound`) and every result above depend only on `propext`, `Classical.choice`, `Quot.sound` (`make check-sorry`). So do the chip and RTL corollaries: the chip refinement they compose with (`chip_lane0_eq_runF`, `chipLane0In_pin`, `chipOutputs_uo_lane0`, `Chip.Rel`) no longer uses `bv_decide`.

**Limits (v0).**
- Time is rational, not real: `P` and the phase range over rationals `a/b`, `u/v` (dense, but the theorems do not mention reals). The line is an ideal digital signal sampled at clock edges: no glitches, noise or synchroniser latency, and `P` is constant within a frame.
- Receiver shape only: the head must be `WAITPIN_FALL` on the line pin and the program must re-synchronise with one `WAITPIN_HI` on the same pin before returning. A receiver that returns to the head without it, or waits on anything else, is rejected, not analysed.
- The receiver theorem is about timing: each sample reads its data bit into the carry. It does not prove the byte assembled in the register or published by `HOST_TX` (that is `uartRx_frame`, per program), nor when it is published.
- The transmitter contract is UART-shaped, LSB first; data shifted out MSB first (`OUTBIT` with `msb = 1`) is unknown to the abstraction, so such programs are rejected. The no-byte polling path is not analysed (`uartTx_idle` covers the shipped one).
- Chip/RTL corollaries are for lane 0 with the identity crossbar, because `chip_lane0_eq_runF` exists only for lane 0.
- `make timing-check` runs the compiled checker (trusting the Lean compiler); the theorems in `Results` are checked by the kernel. The diagnostic text is computed alongside the verdict and is not itself proved.

### 1.3 On-chip load-time program checker (`PlumbVerifier`, `VerifierProofs`, `VerifierSound`)

Each lane has a 21-bit checker register (`PlumbVerifier`: 86 flip-flops in all, +2.4% area in `make synth-ihp`, 453,098 to 463,897 µm² at the slow corner; not on the critical path, slack stays above +6 ns slow) that
consumes the words of an `0x1` load one per write and decides
`Plumb.Spec.checkProgram`. The safety property is `Plumb.Spec.ProgramSafe p`: 1 to 64 words,
none reserved (`CODEC 0xF`, `WAITEVT` mode 3), every `JMP`/`DJNZ` target `< |p|`, last word an
unconditional `JMP`. In strict mode (the default) `lane_en[k]` can only be set for a verified lane
whose PC is inside its program, and any write to lane `k`'s memory clears `lane_en[k]`. The debug
override `0xA` is sticky until reset and shows in bit 6 of every status readback (`0x7`, `w[2]=1`:
`{verified, override, addr[5:0]}`; on rejection `addr` is the offending word).

| Theorem | Guarantee |
| --- | --- |
| `ckStepExpr_eval`, `ckAllowExpr_eval`, `ckStatusExpr_eval` | The LambdaHDL expressions the checker is emitted from compute the spec functions `ckStep`, `ckAllow`, `ckStatus` (packed) for all states and words |
| `chip_refines` (extended) | The whole-chip refinement now includes the four checker registers, the override bit and the readback select (`Rel.ck0..ck3`, `Rel.bypass`, `Rel.rbStatus`): after any input sequence from reset, every checker register is the packed `ckFeed` state of the spec |
| `checkProgram_iff` | (ii-a) `checkProgram p = true ↔ ProgramSafe p`: the word-at-a-time fold decides exactly the property |
| `safe_pc_in_bounds` | (ii-b) If `checkProgram p = true`, then for every input trace, every start PC `< |p|` and every `n`, the lane's PC after `n` cycles is `< |p|` and the word it fetches is legal. `stepLane_pc` is the one-step lemma (any next PC is `pc + 1`, `pc`, or a jump target) |
| `chip_safe_run` | Invariant of the chip spec over every host/pin input sequence from reset: each lane's checker state equals `ckFeed` of the words its memory holds, and every enabled lane (override off) runs a checked program with its PC inside it |
| `chip_runs_only_checked` | (iii) Chip spec: with the override off, an enabled lane's loaded program passes `checkProgram`, is `ProgramSafe`, its PC is inside it, and the fetched word is legal |
| `chip_rejected_lane_idle` | Chip spec: with the override off, a lane whose checker says not verified is not enabled |
| `rtl_checker_matches` | (i) RTL, any input sequence from reset: if no load error was recorded, lane `k`'s checker register is `ckFeed` of the program in its RTL memory, and its `verified` bit equals `checkProgram` of that program |
| `rtl_runs_only_checked`, `rtl_rejected_lane_idle` | (iii) The same two corollaries stated on the emitted RTL's registers and memories, through `chip_refines` |

All of these depend only on `propext`, `Classical.choice` and `Quot.sound` (`ckStepExpr_eval`:
`propext`, `Quot.sound`); none uses `bv_decide` or `native_decide`. `make verify-asm` runs the
compiled `checkProgram` on every shipped and timing program (24, plus the 4 Concrete-compiled ones
in `test_09`): all pass. `test_21_onchip_load_checker` loads three bad programs (jump past the end,
reserved word, no final `JMP`), reads back `verified = 0` and the offending address for each,
enables all four lanes and checks the rejected lanes stay idle, then turns on the override and
checks it is visible and lets them run, in lockstep with Lean. The fuzzer and Plumb Studio
include rejected programs and the override.

**What it does not say.** The property is about control flow only: no fall-through, no jump out
of the program, no reserved word. It says nothing about timing, pin behaviour or protocol
correctness, and a checked program can still loop forever or drive any pin its crossbar allows.
`rtl_checker_matches` assumes no load error; after an out-of-order or reserved write the register
still equals the spec's `ckFeed` state (`chip_refines`), but the memory may no longer hold the
words in load order, so the statement is the spec-level one. lambda-hdl now ships a verified
`foldChecker` combinator; this checker does not use it (the lakefile pins an earlier lambda-hdl,
and `ckFeed` is already the fold the proofs use), so moving to it is follow-up work.
### 1.4 Edge schedules with control flow (`lean/Plumb/Timing/Sched*.lean`, `make timing-check`)

§1.1 gives exact timing for straight-line blocks and §1.2 for two fixed contract shapes. This
subsection covers **whole programs with control flow**: `DJNZ` loops with a counter set by `LDI`,
jumps on known and unknown values (both sides are followed), `WAITR` on a known register, the ALU,
`ADDI`, `CODEC`, `WAITEVT`, all `HOST_IO` forms, and the external waits.

**Segments.** A *stop* instruction is one whose release the lane does not control: `WAITPIN`,
`WAITEVT` mode 0, `HOST_RX` (whether the FIFO holds a byte), `JMP` to itself (a halt), and any
address the contract lists as a *head*. A head adds no assumption; it only restarts the segment
clock, to cut a loop whose trip count depends on data. A *pin write* is `SETPIN`, `SETOE`,
`OUTBIT` or `HOST_IO` sub 3; `pins_hold` proves these are the only instructions that change
`outPin`/`outOe`. The *monitor* (`monRun`) is a function of the concrete run. It holds the address
of the last stop the lane issued (the segment), the cycles since that issue (the *offset*; a
stalled wait issues every cycle, so offset 0 is the cycle it released), and the cycles since the
last stop or pin write (the *gap*).

**Certificate and checker** (`Plumb.Timing.Sched`). A certificate is a finite graph of abstract
states (`AState` from `Abstract`: `pc`/`delay` exact, registers, carry and pins constant, a bit of
the last `HOST_RX` byte, or unknown). Each node carries its segment, an offset interval
`[lo, hi]`, a gap interval `[glo, ghi]` and successor indices. `checkCert` checks every node
locally. Every abstract successor (`asucc`: both sides of a branch on an unknown value, stall and
release of a wait, byte and empty for `HOST_RX`) must be covered by a listed successor. The
intervals must advance exactly as the monitor does. A loop that never passes a stop would need
`hi` to grow for ever, so no certificate exists: data-dependent loops are rejected, not
approximated. `checkProgram` adds that node 0 covers the reset state. A node may also stand for
a run of consecutive pending-delay cycles (`Node.run`, at most the delay, so no instruction issues
inside it), which keeps a long `NOP` loop to one node per iteration. The certificate is built
by an unverified exploration (`SchedBuild.buildCert`: joins states with the same segment, `pc`,
`delay` and registers, then labels the intervals in topological order), and only the checker is
trusted.

| Theorem | Statement |
| --- | --- |
| `asucc_sound` | One step: for every abstract state, concrete state it describes and input, some abstract successor describes the next concrete state. |
| `cert_sound` | `checkCert rom sp cert = true` → for **every** input sequence (pins, event bus, host FIFO, codec response), on **every** cycle `τ`, the lane's state is described by a node whose segment is the monitor's and whose intervals contain the monitor's offset and gap. |
| `sched_edge` | Under the same hypotheses: if `outPin` or `outOe` changes between `τ` and `τ + 1`, the lane issued a pin write at `τ`, at a node at that address whose `[lo, hi]` contains the write's offset in its segment and whose `[glo, ghi]` contains the gap since the previous write. When `lo = hi` the edge's cycle is exact. |
| `clock_bounded` | The lane issues a stop at least every `maxHi cert` cycles: no unbounded loop between waits. |
| `cert_from_reset` | `checkProgram rom sp cert = true` → all three, from the lane's reset state. |
| `chip_cert_sound`, `chip_sched_edge` | The same for **any lane `i`** of `chipRun` in run mode, on the physical pins the output crossbar routes from lane `i` (value, and `uio_oe` for `uio` pins). The other three lanes' programs and states are arbitrary (`lane_trajectory`, `pin_from_lane`). |
| `rtl_cert_sound`, `rtl_sched_edge` | The same on the `PlumbCore` design after any prefix from reset: the RTL register `lane{i}_st`, and `{uio_out, uo_out}` bit `p` / `uio_oe` (`rtl_lane_reg`, `rtl_pins`). `rtl_sched_edge` assumes the 10BASE-T serializer is disabled after the prefix (`ethOffAfter`, as in `RtlLaneIsolation`): during a serializer frame the serializer, not the lane, drives that lane's TX pins. |
| `cert_soundG`, `sched_edgeG`, `cert_from_resetG` | The same for a certificate in any representation (`CertOk`, `ProgramOk`: a node list and a successor lookup); the chip and RTL theorems take this form. |
| `Certs.<Program>.check`, `.ok` | For each of the 23 shipped programs: `checkProgramC (romOf words) spec cert = true`, **evaluated by the kernel** (`decide +kernel`), and the resulting `ProgramOk`. |

The only hypothesis on the environment is `ValidAssum` (`ChipValid` on the chip): the FIFO holds
a byte whenever the lane issues `HOST_RX` at an address the contract lists in `valid`. It is
vacuous for `valid = []`, which every shipped contract uses. Every `HOST_RX` is then a stop, and
both outcomes are analysed.

**Shipped programs** (`firmware/timing/contracts.json`, kind `sched`). `make timing-check` runs the
compiled `plumb-timing sched` on each of the 23 shipped programs in `firmware/programs/` (the
census and blind-trial programs are covered below). That builds the
certificate, runs `checkProgram`, and prints the schedule read off the checked certificate: per
segment, each pin write's offset, gap and abstract pins after it. The output must match
`firmware/timing/schedules/<program>.txt` byte for byte (`scripts/timing_check.py --update`
regenerates it). **All 23 pass**: 66 segments and 3,452 scheduled pin writes, 3,282 of them at an
exact offset. `eth_10m_serializer_tx` has no pin writes of its own: it feeds the 10BASE-T
serializer through `HOST_TX`, and the serializer, not the lane, drives the TX pins (the
certificate still bounds its loops: a stop at least every 2,704 cycles). The rest are intervals, where paths of different lengths reach the same abstract
state: one cycle in `onewire_master` (the presence-pulse branch), and from one cycle up to
several 33-cycle bit times in `usb_ls_hid`, `usb_ls_tx` and `usb_ls_hid8_tx`. Examples:
`uart_tx` issues the START write at +3 after its `HOST_RX` (the pin changes at +4), then a write
every 8 cycles. `ws2812_tx` issues each bit's high write at +3 + 62k and its low write 20 or 40
cycles later. `usb_ls_tx` drives SYNC on an exact 33-cycle grid from the `WAITEVT` release.

Nineteen programs pass from reset with no heads. Four need heads; without them the checker
rejects them, and each is listed in `contracts.json` as an expected failure with its reason:

| Program | Heads | Why it fails without them |
| --- | --- | --- |
| `can_20_tx` | 11 | The bit loop runs `N` times with `N` read from the host, plus data-dependent stuff bits; nothing bounds the time from the `HOST_RX` at pc 2 to the next stop. With the head, each bit is a segment (100 cycles, exact). |
| `usb_ls_rx` | 17 | The SE0 wait is a `READ_PINS`/`JNZ` poll loop, not `WAITPIN`, so it can spin for ever. |
| `usb_ls_tx` | 37, 52 | The byte-stage counter `r2` comes out of `CODEC_CRC_LO` (unknown to the analysis), and whether the codec requests a stuff bit (`r3` after `CODEC_FEED`) is not modelled, so two loops have unknown trip counts. With heads: per-byte and per-stuff-bit segments. |
| `usb_ls_hid8_tx` | 28, 57 | Same as `usb_ls_tx` (stage counter from `CODEC_CRC_LO` / `HOST_RX`; stuff bits). |

**Census and blind-trial programs: not covered.** `firmware/programs/` also holds the 48 census
programs (`docs/CENSUS.md`) and 11 `blind_*` trial programs. They have no `sched` contract, golden
schedule or kernel certificate: they are tested-only additions, and this subsection's claim is
about the shipped set. Run without heads, the compiled analysis accepts 17 census programs
(`am230x_host`, `caliper_tx`, `dmx512_tx`, `em4100_tag`, `flexray_tx`, `gameboy_link`, `i2s_tx`,
`j1850_vpw_tx`, `mdio_host`, `midi_tx`, `nes_gamepad`, `sbus_tx`, `sdq_master`, `st7735_lcd`,
`tdm_tx`, `tlc5620_dac`, `xy2_100_tx`) and 3 blind ones (`blind_ir_irmp`, `blind_lpc`,
`blind_usb_power_delivery`). It rejects 14 census and 3 blind programs for a data-dependent loop
with no wait in it (`avr_pdi`, `canfd_tx`, `em4305_reader`, `graycode`, `maple_host`,
`microwire_host`, `miller_tx`, `ps2_device`, `sent_tx`, `sle4442_reader`, `spdif_tx`,
`spi3w_master`, `stepper_motor`, `t55xx_writer`; `blind_lpc_clk`, `blind_usb_power_delivery_rx`,
`blind_usb_power_delivery_sop`), which would need heads chosen per program. The other 17 census
and 5 blind programs exceed the 200,000-state exploration cap (`cjtag_oscan1`, `hdq_master`, the
four IR transmitters, `jtag_host`, `lin_master_tx`, `modbus_rtu_tx`, `morse_tx`, `oregon_v3_tx`,
`qi_rx_packet`, `rc_encode_tx`, `sd_cmd_host`, `servo_pwm`, `swim_host`, `wiegand_tx`;
`blind_cec`, `blind_dali`, `blind_ir_irmp_mod`, `blind_pjdl`, `blind_usb_power_delivery_phy`):
the analysis keeps one abstract state per combination of known register values, and these
programs have too many. Adding
the accepted ones is a contract and a golden file each, plus their kernel time; it is follow-up
work, not done here.

No shipped contract assumes anything about the FIFO (`valid = []`). An assumption such as "the
FIFO is never empty at pc 16" (`valid=16` for `ws2812_tx`) would merge the per-byte segments into
one longer schedule. It would be a hypothesis of the theorem, not something proved.

**The claim, precisely.** For every program `rom` and every contract `sp` for which `checkProgram`
accepts a certificate, the following holds on the chip model and on the `PlumbCore` RTL. In every
run-mode execution of lane `i` from reset (RTL: after any configuration prefix, with the lane's
state described by node 0), for every input sequence and whatever programs the other three lanes
run, every change of a physical output pin routed from lane `i` happens one cycle after a pin
write issued at a segment offset inside the interval the certificate gives for that write. The
offset counts cycles from the last stop the lane issued. That is "every edge is on its proved
schedule, relative to the last external event", not "no edge is ever late" in absolute time:
when a segment starts depends on the outside world (a pin, another lane, the host), by design.

What this does **not** say:
- Not for every program. Programs the checker rejects get no theorem (it says why, e.g.
  "data-dependent loop through pcs [17, 18, 19, 20]"), and a head weakens the schedule to
  per-iteration segments.
- Not across configuration-mode cycles (the host may rewrite instruction memory or soft-reset
  lanes), as in §1.1.
- Digital and cycle-level only: no analog effects, pad delay, skew between pins or clock jitter.
- The printed schedules (`firmware/timing/schedules/`) come from the compiled `plumb-timing`, and
  the printing is not proved. The verdict itself does not depend on compiled code (next paragraph).

**Kernel-checked verdicts** (`lean/Plumb/Timing/SchedKernel.lean`, `lean/Plumb/Timing/Certs/`).
`make timing-check` is the fast path: the compiled checker. For a theorem that trusts no compiled
code, `scripts/gen_sched_certs.py` writes each shipped program's certificate as Lean data (one
natural number per node, in chunks of 64 so the kernel's list lookup stays short) and proves
`checkProgramC … = true` by `decide +kernel`. A large certificate is split into parts of 8
chunks, each its own module, so `lake` checks them in parallel (`checkProgramC_of_parts`).
`make timing-kernel` (part of `make all`, not of CI's `make lean`) builds all of them and prints
their axioms (`Plumb.Timing.CertsAudit`). It checks at most `JOBS` modules at once (default 4,
`scripts/timing_kernel.py`, at nice 15): all 88 modules took 11 minutes wall at `JOBS=4`. `make
timing-check` checks the generated modules are up to date with the programs (`gen_sched_certs.py
--check`). All 23 pass; none was too slow to include. Kernel time per program (sum over its parts,
and the longest part, which bounds the wall time). These were measured with every module of every
program building at once, so they are contended and overstate the uncontended time (they add up to
about 2.3 CPU-hours); the three marked * were measured alone, one thread:

| Program | Nodes | Parts | Kernel time, total (longest part) |
| --- | ---: | ---: | ---: |
| `ManchesterRx`* | 33 | 1 | 1 s (1 s) |
| `UartRx` | 36 | 1 | 3 s (3 s) |
| `UartTx` | 42 | 1 | 3 s (3 s) |
| `SpiMaster` | 59 | 1 | 6 s (6 s) |
| `I2cMaster` | 118 | 1 | 10 s (10 s) |
| `UsbLsRx`* | 156 | 1 | 3 s (3 s) |
| `UsbLsHid` | 177 | 1 | 11 s (11 s) |
| `Eth10basetS0` | 182 | 1 | 15 s (15 s) |
| `ManchesterTx` | 186 | 1 | 14 s (14 s) |
| `Eth10basetS1` | 281 | 1 | 49 s (49 s) |
| `Eth10mSerializerTx`* | 293 | 1 | 14 s (14 s) |
| `Ws2812Tx` | 449 | 1 | 90 s (90 s) |
| `Eth10basetRxBridge` | 452 | 1 | 99 s (99 s) |
| `SwdHost` | 496 | 1 | 51 s (51 s) |
| `Eth10basetStreamFcs` | 712 | 2 | 149 s (107 s) |
| `Eth10basetFcs` | 961 | 2 | 207 s (137 s) |
| `UsbLsTx` | 979 | 2 | 162 s (82 s) |
| `UsbLsHid8Tx` | 1,066 | 3 | 199 s (110 s) |
| `Can20Tx` | 1,167 | 3 | 338 s (224 s) |
| `Eth10basetStreamTx` | 1,769 | 4 | 312 s (99 s) |
| `MitmInjector` | 2,052 | 5 | 848 s (236 s) |
| `OnewireMaster` | 4,527 | 9 | 2607 s (447 s) |
| `Eth10basetTx` | 12,999 | 26 | 2992 s (270 s) |

**Axioms.** Every theorem in this subsection, lane, chip and RTL, uses only `propext`,
`Classical.choice`, `Quot.sound` (`AxiomAudit.lean`, `make check-sorry`), and every
`Certs.<Program>.ok` only `propext`, `Quot.sound` (`CertsAudit.lean`, `make timing-kernel`). The
RTL corollaries reach the RTL through `chip_refines`, which is now kernel-only, so they no longer
depend on `Lean.ofReduceBool`. `decide +kernel` adds no axiom.

---

## 2. Lockstep simulation (28 cocotb tests: Verilator, Icarus; gate level and post-layout for the earlier 18)

Every single cycle compares `(uo_out, uio_out, uio_oe)` bit-for-bit against compiled Lean 4 `plumb-golden` AND validates wire waveforms with independent protocol decoders:

| Test | Protocol / Scenario | Result |
| --- | --- | :-: |
| `test_01_uart_tx_and_crossbar` | UART TX (8N1, `0xA5` & `0x3C`) + dynamic Pin Crossbar mirror onto `uo_out[5]` | PASS |
| `test_02_uart_rx` | UART RX (8N1, `0xD3`) driven by independent TX + `HOST_TX` readback, checked 72 cycles after the START edge | PASS |
| `test_02b_uart_rx_back_to_back_fractional_baud` | UART RX, 3 frames back to back (no gap) at 7.76, 8.0 and 8.24 cycles/bit (±3%), several start phases; each byte read back between frames | PASS |
| `test_03_spi_master_full_duplex` | SPI Master Mode 0 (`MOSI=0x9E`, `MISO=0x6B`) vs independent SPI slave | PASS |
| `test_04_i2c_open_drain_master` | Open-drain I2C master at 100 kHz on `uio[0..1]` against an independent slave at 0x53: write to 0x53 ACKed, write to 0x2D NACKed, read back by the firmware; tLOW, tHIGH, tHD;STA, tSU;DAT, tSU;STO and the SCL period measured on the wire against the standard-mode minimums | PASS |
| `test_04b_i2c_fast_mode_400khz` | The same program with its two rate words set for 400 kHz: two back-to-back writes, every fast-mode minimum including tBUF | PASS |
| `test_05_usb_ls_codec_and_bitstuff` | Low-Speed USB differential `J/K/SE0` on `0xFF` (triggers bit-stuffing!) + HW CRC-16 check | PASS |
| `test_06_concurrent_multilane_and_mitm_fault_inject` | 3 concurrent protocols: Lane 0 UART RX (`0x42`) → Event Crossbar → Lane 1 MitM glitch + Lane 3 SPI | PASS |
| `test_07_constrained_random_4lane_lockstep` | Constrained-random 4-lane programs across all 16 opcodes, random crossbars, codec contention & soft-reset | PASS |
| `test_08_usb_ls_bidirectional_hid_enumeration` | Bidirectional Low-Speed USB 1.1: `SETUP → DATA0 → ACK(0xD2)`, `IN → DATA1(0xFF, stuffed=2, CRC16=0xB001)`, `IN → DATA1('a'/0x04, CRC16=0xB001)` | PASS |
| `test_09_concrete_compiled_firmware` | Capability-checked **Concrete** compiler (negative capability check + ALL 4 Concrete protocols `uart_tx.con`, `spi_master.con`, `i2c_master.con`, `ws2812_tx.con` running concurrently!) | PASS |
| `test_10_ws2812b_neopixel` | WS2812B at datasheet timing: a two-LED frame (6 bytes, 2 streamed while it is sent) and a one-LED frame; every high and low time within ±150 ns of the datasheet, whole 24-bit GRB words, reset gap > 280 µs after each frame | PASS |
| `test_11_onewire_single_pin_master` | Dallas 1-Wire master at standard speed on `uio[0]` against a slave timed in microseconds: reset 500 µs, presence, Skip ROM `0xCC` written, `0x5B` read back; slot, write-0/1 low, recovery and tRSTH times checked | PASS |
| `test_12_manchester_codec_loopback` | Hardware Manchester Codec mode (`0x08`) TX→RX loopback (`0x73`) | PASS |
| `test_13_usb_ls_8byte_hid_keyboard_report` | **Full 8-Byte USB 1.1 HID Boot Keyboard Report** (`00000b0000000000` + hardware CRC-16 `residue == 0xB001`, 64/64 inst!) | PASS |
| `test_14_4lane_simultaneous_kitchen_sink` | **All 4 Lanes Concurrent:** UART (`0x55`) + WS2812B (one LED, datasheet timing) + open-drain I2C at 100 kHz (`0x7E`, ACKed by a slave) + Full-Duplex SPI (`0xB4/0x2D`) | PASS |
| `test_15_ethernet_10baset_udp_pcap` | **Jane Street Stretch Goal #2 — 4-Lane 10BASE-T Ethernet II + IPv4 + UDP (`"PLUMB!"`):** 576/576 Manchester bits @ exact `25.000` cyc/half-bit, 0 contention, live HW IEEE 802.3 CRC-32 FCS `0xA85461C6` (residue `0xDEBB20E3`), exports Wireshark `.pcap` | PASS |
| `test_16_live_streaming_10baset_ethernet` | **Non-Halting Live-Streaming 10BASE-T NIC (`stream_en=1`):** Dynamic host-streamed 64B Ethernet+IPv4+UDP (`"JANE STREET!"`), 0 bytes hardcoded in IMEM, 0 pauses, 0 contention, HW CRC-32 residue `0xDEBB20E3` | PASS |
| `test_17_can20_open_drain_frame` | CAN 2.0A at 500 kbit/s (100 cycles/bit) on `uio[0]`, wired-AND with an independent receiver: ID `0x7C1` data `00 FF 55` (both stuff polarities) ACKed by the receiver, ID `0x123` sent with the receiver offline (NACK); edges on the bit grid, CRC-15, recessive delimiters and EOF, ACK read back by the firmware | PASS |
| `test_21_onchip_load_checker` | Load-time checker, strict mode: `uart_tx` verified and running; 3 bad programs rejected with their addresses read back (`verified = 0`), their lanes idle after `LANE_EN 0xF`; the override (`0xA`) visible in the status and letting them run | PASS |
| `test_18_ethernet_rx_to_uart_bridge` | **10BASE-T Manchester RX + Hardware CRC-32 Validator → Event Xbar Bridge:** Decodes Manchester frame, validates all 4 bytes against `0xDEBB20E3`, triggers peer Lane 1 via Event Crossbar | PASS |
| `test_jitter_uart_rx` | UART RX, random frames back to back at 0 %, the proved corners (−5.882 %, +4.348 %) and ±2 % with ±1 cycle of jitter (fast subset of `make jitter-sweep`) | PASS |
| `test_jitter_manchester_rx` | `manchester_rx` with frames back to back as `manchester_tx` sends them, 0 % and +1.5 % / −1 % with ±1 cycle of jitter | PASS |
| `test_jitter_eth_rx` | `eth_10baset_rx_bridge`, random payload + CRC-32, 0 % and ±0.01 % with ±2.5 cycles of jitter | PASS |
| `test_jitter_usb_ls_rx` | `usb_ls_rx`, random PIDs at the USB minimum inter-packet gap (2 bit times), 0 % and ±1.5 % with ±2 cycles of jitter, −1.5 % with the tUJR1 jitter (±3.8 cycles per edge) | PASS |

All **18** tests pass identically across **Verilator RTL**, **Icarus Verilog `-g2012` (`tb.fst`)**, **Yosys post-synthesis gate-level simulation with `--x-initial unique` randomized ASIC FF power-up**, AND **official Tiny Tapeout power-aware post-layout IHP 130nm CMOS5L gate-level simulation (`GL_TEST`, `tt_um_plumb.pnl.v` + `sg13cmos5l_stdcell.v` + `sg13cmos5l_udp.v` with `-DGL_TEST -DFUNCTIONAL -DUSE_POWER_PINS -DUNIT_DELAY=#1` — `18/18 PASS`, `160,523` cycles, `0` divergences vs Lean 4!)**.

The gate-level and post-layout figures are from the 18-test suite before the real-world timing
change. The protocol tests (with `test_04b`, and `test_10`, `test_11`, `test_14` and `test_17` rewritten for datasheet timing, 1-Wire alone runs 108,028 cycles) pass on Verilator and Icarus; the netlist runs have not been repeated yet. `make sigrok-check` also decodes the test captures with sigrok's decoders ([`SIGROK.md`](./SIGROK.md)).

### 2.1 Receive margin under jitter (`make jitter-sweep`, [`JITTER.md`](./JITTER.md))

`test/line_stim.py` renders frames onto an input line with transmitter frequency error, uniform
and Gaussian per-edge jitter, duty-cycle distortion and glitches, rounded to the 20 ns sample grid.
`test/test_jitter.py` sends random frames back to back at the minimum legal gap to `uart_rx`,
`manchester_rx`, `eth_10baset_rx_bridge` and `usb_ls_rx` in Lean lockstep and counts frame and
bit errors over a frequency error × jitter grid (1,000 frames at the key points, 100 elsewhere);
`scripts/jitter_report.py` draws the pass region against the spec. The UART receiver's
zero-error region contains the timing checker's proved range `P ∈ [23/3, 17/2]` (both corners
pass 1,000 frames; 0.25 % beyond, ~10 % of frames fail). The sweep found `manchester_rx` losing
frames sent back to back by `manchester_tx`, `usb_ls_rx` misreading host packets 2 bit times
apart, and `usb_ls_rx` sampling 4 cycles early (a host 1.5 % slow lost 4.8 % of packets at the
USB receiver jitter tolerance); all three are fixed. The full sweep is outside `make all` (about an hour); `make test` runs
the four `test_jitter_*` tests above.

Seven directed tests close the gaps that mutation testing found ([`MUTATION.md`](./MUTATION.md)), all in Lean lockstep: `test_22_operand_select_matrix` (every opcode variant with every `rd × rs` pair and pin index and three register files, the register file dumped to the pins after each operation), `test_23_codec_mode_matrix` (all 16 codec modes, CRC-32 plain and Manchester, `CRC_RAW`, every read port into every register), `test_24_host_rx_fifo_overflow` (a fifth push into a full FIFO at every pointer offset), `test_25_codec_contention_shared_response` (two lanes on the codec in the same cycle, including the codec's last output bit), `test_26_eth_serializer_back_to_back_frames` (a frame queued during the inter-frame gap, both FCS checked), `test_27_eth_serializer_config_matrix` (FCS off, other source and override lanes, other half-bit lengths, configuration traffic mid-frame, every non-`HOST_TX` opcode on a source lane) and `test_28_disabled_lanes_stay_idle`. `test/test_replay.py` replays a formal counterexample from reset; it is skipped unless `PLUMB_REPLAY` names a trace.

---

## 3. Differential fuzzing, 101,064 cycles (`make fuzz-100k`)

Executed via C++ Verilator (`test/fuzz_100k.cpp`) against compiled Lean 4 `plumb-golden`:

| ISA / Hardware Feature Bucket | Coverage | Result |
| --- | :-: | :-: |
| Opcodes (`0x0..0xF`) | **16 / 16 (100%)** | PASS |
| ALU Sub-Operations (`0x0..0xF`) | **16 / 16 (100%)** | PASS |
| Shared Codec Commands (`0x0..0xE`, incl. CRC5/16/32, NRZI, Stuff, Manchester, `RESET_32`) | **15 / 15 (100%)** | PASS |
| `WAITPIN` Edge/Level Modes (`LO/HI/RISE/FALL`) | **4 / 4 (100%)** | PASS |
| `JMP` Branch Modes (`JMP/JNZ/JZ/JC`) | **4 / 4 (100%)** | PASS |
| `WAITEVT` Synchronization Modes (`BLOCK/POLL/READ`) | **3 / 3 (100%)** | PASS |
| `HOST_IO` Sub-Operations (`HOST_TX/HOST_RX/READ_PINS/WRITE_PINS`) | **4 / 4 (100%)** | PASS |
| 32-bit SPI Host Loader Commands (`1..8`, incl. `stream_en`) | **8 / 8 (100%)** | PASS |
| **Total Differential Cycles Verified (0 Divergent Bits)** | **101,064 cycles** | **PASS** |

---

## 4. Physical sign-off, SAT equivalence, PDR and FPGA

- **Lint:** `verilator --lint-only -Wall --top-module tt_um_plumb src/*.sv` → **0 warnings, 0 errors**; LibreLane Yosys synthesis warnings (`docs/layout/tt_warnings.md`) → **0 warnings**.
- **Full Routed IHP 130nm CMOS5L (`ihp-sg13cmos5l`) GDS Hardening (`LibreLane 3.1.0.dev4`, `tt_tool.py --harden --pdk ihp-sg13cmos5l`, archived in [`docs/layout/`](./layout/)):**
  - **Die & Physical Layout (`8×4` Tiny Tapeout tiles):** `1,724.16 × 710.64 µm` (`1.225 mm²`), **`51.954%` routing utilization** (`57.76%` stdcell utilization), **`48,847` active cells** (`4,808` `sg13cmos5l_dfrbpq_1` FFs, `24,848` multi-input comb, `10,244` buffers, `4,745` hold delay cells, `249` antenna diodes) + `63,207` decap/fill = `112,054` total instances, **`2.428 m`** wirelength (`2,427,926 µm`), **`319,473` vias**, **`48,400` routed nets**.
  - **Post-Layout Multi-Corner OpenSTA @ 50 MHz (`20.0 ns` clock period — `0` setup & `0` hold violations across ALL 3 corners!):**
    - **Worst-Case Slow (`nom_slow_1p08V_125C`, 1.08 V, 125 °C):** Setup worst slack **`+1.913 ns`** (`TNS = 0`, **`55.3 MHz`** post-layout Fmax) · Hold worst slack **`+0.634 ns`** (`TNS = 0`).
    - **Typical (`nom_typ_1p20V_25C`, 1.20 V, 25 °C):** Setup worst slack **`+6.771 ns`** (reg-to-reg **`+8.456 ns`**, `TNS = 0`, **`75.6 MHz`** post-layout Fmax) · Hold worst slack **`+0.305 ns`** (`TNS = 0`).
    - **Best-Case Fast (`nom_fast_1p32V_m40C`, 1.32 V, -40 °C):** Setup worst slack **`+8.533 ns`** (reg-to-reg **`+12.394 ns`**, `TNS = 0`) · Hold worst slack **`+0.118 ns`** (`TNS = 0`).
  - **Power & IR Drop (`nom_typ_1p20V_25C` @ 50 MHz):** **`17.80 mW`** total (`14.82 mW` internal + `2.94 mW` switching + `36.5 µW` leakage); **`0.252 mV`** worst-case `VPWR` IR drop (`0.021%` of 1.20 V); **`0` power-grid violations**.
  - **Physical Sign-Off (100% Clean):** **`0` OpenROAD DRC errors**, **`0` antenna violations**, **`0` Magic DRC errors**, **`0` illegal overlaps**, **`0` Netgen LVS errors** (`0` device/net/pin/property mismatches).
  - **Official Tiny Tapeout Precheck (`10/10 ✅`, [`docs/layout/precheck_results.md`](./layout/precheck_results.md)):** `KLayout pin label overlapping drawing` ✅, `KLayout SG13CMOS5L DRC` (BEOL/off-grid/angle/pin/forbidden/recommended, `0` violations) ✅, `KLayout zero area` ✅, `KLayout Checks` ✅, `Pin check` ✅, `Boundary check` ✅, `Layer check` ✅, `Cell name check` ✅, `Analog pin check` ✅, `Verilog syntax check` ✅.
  - **Post-Layout Power-Aware Gate-Level Sim (`GL_TEST`, Icarus Verilog + `tt_um_plumb.pnl.v` + `sg13cmos5l_stdcell.v` + `sg13cmos5l_udp.v`):** **`18/18 PASS`** (**`160,523` cycles**, **0 divergences** vs Lean 4 `plumb-golden`!).
- **Pre-Layout IHP 130nm CMOS5L Local Synthesis (`make synth-ihp`):** `32,688` stdcells (`38.4%`), `+12.27 ns` typ / `+7.87 ns` slow pre-layout ABC slack @ 50 MHz.
- **7/7 Yosys SAT Proofs (`test/run_yosys_checks.sh`):** Combinational & temporal-induction SAT equivalence across `PlumbLaneStep`, `PlumbCodecStep`, `PlumbPinXbar`, `PlumbEventXbar`, `PlumbRxFifo`, sequential `PlumbLane`/`PlumbCodec`, and `rtl/gen/plumb_design.sv` ≡ `src/*.sv`.
- **Mutation testing (`scripts/mutants.py`, [`MUTATION.md`](./MUTATION.md)):** 200 single-operator mutants of `src/*.sv` at `fa2f11b` (seed 2026, cocotb suite + 30,000-cycle fuzzer): 164 killed, 21 proved equivalent (Yosys SAT miter or SymbiYosys PDR), score **164/179 = 91.6%**; the 15 gaps are closed by `test_22`, `test_25`–`test_28`. First sample (100 at `1b22d0e`): 66/92 → 92/92.
- **Routed-netlist equivalence (`make routed-equiv`, section 5):** `src/*.sv` ≡ the post-place-and-route netlist from Tiny Tapeout's CI run (`layout-cb02e83`): 4,808/4,808 points proven by induction plus a reset lemma, 0 unproven; 4/4 planted single-gate mutants rejected.
- **SymbiYosys (`abc pdr`, `mode prove`):** `Property proved. Time = 2.23 sec — DONE (PASS, rc=0)` proving all **21/21** safety assertions unboundedly (`∀ t ≥ 0`): config Hi-Z, reset identity, **4× FIFO non-overflow (`cnt <= 4`)**, run-mode IMEM/crossbar/`stream_en` immutability, and disabled-lane isolation across **all 4 lanes (`lane0_st..lane3_st`)**.
- **Plumb Studio Browser Playground Verification (`make verify-playground`):** **242,969 cycles** across 8 demos (incl. live-stream 10BASE-T Ethernet, CAN 2.0A, 1-Wire and WS2812B; the embedded WS2812B, I2C, CAN and 1-Wire programs are checked word for word against `firmware/programs/`) match compiled Lean 4 `plumb-golden` with **0 divergences**.
- **ULX3S 85F FPGA P&R (`nextpnr-ecp5`):** **`49.22 MHz`** (`PASS` at `25.00 MHz`), `14%` LUT4s, `5%` DFFs (`4,808/83,640`).

---

## 5. Routed-netlist equivalence (`make routed-equiv`)

`src/*.sv` (top `tt_um_plumb`) is proved equivalent to the **routed, post-place-and-route gate
netlist** that Tiny Tapeout's own CI produced from commit `cb02e83`
([run 46911267757](https://github.com/unbalancedparentheses/plumb/actions/runs/46911267757),
release asset [`layout-cb02e83/tt_um_plumb.v.gz`](https://github.com/unbalancedparentheses/plumb/releases/tag/layout-cb02e83),
sha256 `c3b220a7…`). `src/` has not changed since `cb02e83`. `make yosys-sat` (section 4) only
covers Yosys's own re-synthesis; this check covers the netlist that went to the GDS, after
LibreLane's resizing, buffering, hold fixing, clock-tree synthesis and fill insertion.

```bash
nix develop --command make routed-equiv          # proof only (about 5 min)
nix develop --command make routed-equiv-mutants  # proof + negative control (about 14 min)
```

Script: [`test/run_routed_equiv.sh`](../test/run_routed_equiv.sh). Last result:
[`docs/layout/routed_equiv.log`](./layout/routed_equiv.log).

**Result: 0 unproven points.**

| Step | What is proved | Points | Result |
| --- | --- | ---: | :-: |
| [1] Cell models | For each of the 47 logic cell types in the netlist (52 types in all; the other 5 are fill, decap and antenna cells with no outputs), the Liberty function Yosys uses equals the PDK's Verilog/UDP simulation model (Icarus, 4-state compare): exhaustive for every combinational cell, 2,000 random clock/reset/data steps for `sg13cmos5l_dfrbpq_1` | 2,377 vectors | PASS |
| [2a] Reset lemma | With `rst_n = 0`, one clock later every paired register bit and every output bit agree, **from any state of either design** | 4,809 / 4,809 | PASS |
| [2b] Induction | If every paired register bit agrees at cycle *t*, then all 24 output bits agree at *t* and every pair agrees at *t + 1*, for every input | 4,808 / 4,808 | PASS |
| [3] Negative control | 4 single-gate mutants of the routed netlist must be rejected | 4 / 4 killed | PASS |

Together, 2a and 2b give: **after one reset clock, the routed netlist and `src/` produce
identical `uo_out`, `uio_out` and `uio_oe` on every cycle, for every input sequence, whatever
state the flip-flops powered up in.** The 4,808 points of 2b are the 24 output bits and the
4,784 register bits of the netlist; the reset lemma has one extra point, the internal
`rst_n` net that it ties to 0.

**Method.**
- *Gold:* `src/*.sv` → `proc; flatten; memory -nomap -nordff; memory_map; opt -fast`
  (4,788 register bits, of which 4,096 are the four 64×16 instruction memories; no latches,
  no SRAM macros, no asynchronous resets).
- *Gate:* the routed netlist, read with the IHP SG13CMOS5L Liberty file
  (`read_liberty`, IHP-Open-PDK commit `89d42ee`, the one the flow used per
  `docs/layout/pdk.json`), flattened. The netlist has no power pins, so `USE_POWER_PINS`
  plays no role. Of its 112,054 instances, 63,207 fill/decap cells and 249 antenna diodes have
  no outputs and disappear; 4,808 `tiehi` cells become constants; buffers and the 4,745
  hold-fix delay cells become wires. Every `sg13cmos5l_dfrbpq_1` has `RESET_B` tied high,
  so its asynchronous reset is removed as never active (the script asserts no async FF is left).
- *Register correspondence:* `equiv_make` pairs points by name. The flow kept the RTL register
  names (`u_core.imem3[61][0]`, `u_core._sl_103[18]`, …), so no name map is needed.
  24 netlist flip-flops have no RTL name; they are structural duplicates (identical next-state
  logic) of named registers and `opt_merge` folds them in. All 4,784 remaining netlist
  registers are paired. 4 `src/` register bits have no partner (the flow optimized them away);
  the induction leaves them unconstrained, so the proof holds whatever their value.
- *2a:* `rst_n` tied to 0 in both designs, then `equiv_simple -seq 2`.
  *2b:* `equiv_induct -seq 1`, i.e. one-step induction on the paired state with no assumption
  about the initial state. Both end with `equiv_status -assert`, which fails the run if any
  point is unproven.

**Negative control** (`--mutants`). Each mutant changes one cell of the routed netlist
(fixed occurrence numbers, so the run is reproducible), and each must leave at least one point unproven:

| Mutant | Instance | Caught by | Unproven points |
| --- | --- | --- | ---: |
| `nand2_1` → `nor2_1` | `_57550_` | induction | 1 |
| `a21oi_1` → `o21ai_1` | `_58148_` | induction | 9 |
| `mux2_1` with `A0`/`A1` swapped | `_52819_` | induction | 305 |
| `nand3_1` → `nor3_1` | `_47385_` | reset lemma | 1 |

The script also aborts if a mutant run dies before reporting unproven points, so a crash
cannot pass as a kill.

**Caveats.**
- *Trusted base:* Yosys (`read_liberty`, `proc`, memory mapping, `opt`, the SAT-based `equiv_*`
  passes) and the IHP Liberty functions. Step [1] checks those functions against the PDK's
  Verilog models for every cell type used, but the Verilog models are themselves trusted.
  Physical correctness of the layout against this netlist is LVS (section 4), not this check.
- *Undefined values:* Yosys's `proc` turns unassigned branches in `src/` into `x` (for example
  memory write data when the write enable is low). The SAT passes run without `-undef`, so an
  `x` is not treated as a don't-care. That can only make the check stricter (a false failure),
  never let a wrong netlist pass.
- *First clock:* equivalence is claimed from the first clock after reset is asserted, not from
  power-up: before any clock edge the flip-flops hold arbitrary values in both designs.
- *Timing* is not covered (zero-delay, cycle-level semantics). Setup and hold are covered by
  post-layout STA (section 4) and by the timed gate-level simulation of this same netlist (section 6).
- *Rerun on a new layout:* `NETLIST=path/to/tt_um_plumb.v.gz make routed-equiv`. The default
  download is pinned to the `cb02e83` netlist by sha256; if `src/` changes, that netlist is stale and
  the check will (correctly) fail until a new layout is published.

## 6. Timing of the routed netlist: STA and timed gate-level simulation (`make gl-timed`)

Section 5 proves the routed netlist logically equal to `src/` with zero delay. This section
puts the real delays back: OpenSTA on the routed netlist with its extracted SPEF at the three
IHP corners, and the cocotb suite on the same netlist with an SDF back-annotated from that
analysis (Icarus, the PDK's cell models with their `specify` blocks), still compared with the
Lean golden model on every cycle. Full report: [`TIMING_GL.md`](./TIMING_GL.md).

```bash
nix develop --command make gl-timed        # STA + 4 tests at slow 50 MHz (~15 min)
nix develop --command make gl-timed-full   # STA + all 22 tests at slow 50, slow 60, fast 50 MHz
```

Script: [`test/run_timed_gl.sh`](../test/run_timed_gl.sh). Last full result:
[`docs/layout/timed_gl.log`](./layout/timed_gl.log).

| Corner | Setup WNS @ 50 MHz | Hold WNS | Fmax | @ 60 MHz | Timed sim @ 50 MHz |
| --- | ---: | ---: | ---: | ---: | :-: |
| slow (1.08 V, 125 °C) | +1.913 ns | +0.634 ns | 55.3 MHz | −1.421 ns | 22 / 22 PASS, 0 violations |
| typ (1.20 V, 25 °C) | +6.771 ns | +0.305 ns | 86.6 MHz | +4.771 ns | (not run) |
| fast (1.32 V, −40 °C) | +8.533 ns | +0.118 ns | 131.5 MHz | +6.533 ns | 22 / 22 PASS, 0 violations |

- The STA constraints reproduce the flow's sign-off slacks in `docs/layout/metrics.json` exactly.
- Critical path: lane 0's PC → buffer tree → 64:1 `imem0` read mux → decode → ALU → lane-state
  next-state logic (`lane0_st[51]`, `delay[5]`); about 10.7 of its 17.6 ns are buffer cells.
- 60 MHz is met at the typical and fast corners, **not at the slow corner**. All 22 tests also
  pass at slow 60 MHz in simulation, but they do not exercise the failing path; STA is the sign-off.
- Setup/hold: Icarus ignores `$setuphold`, so a generated monitor checks all 4,808 flip-flops
  against their SDF setup/hold on every edge: 0 violations in all 66 runs (383,915 cycles each).
- Not covered: the Tiny Tapeout IO ring and mux (macro only), min/max RC extraction (nominal SPEF
  only). See the caveats in `TIMING_GL.md`.
