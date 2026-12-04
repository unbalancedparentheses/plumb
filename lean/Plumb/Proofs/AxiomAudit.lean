import LambdaHDL
import Plumb.Asm
import Plumb.Concrete
import Plumb.Proofs.CrossbarProofs
import Plumb.Proofs.CodecProofs
import Plumb.Proofs.FifoProofs
import Plumb.Proofs.LaneProofs
import Plumb.Proofs.FirmwareProofs
import Plumb.Proofs.SystemProofs
import Plumb.Proofs.ShippedFirmware
import Plumb.Proofs.SwdHost
import Plumb.Proofs.ChipFirmware
import Plumb.Proofs.ChipRefinement
import Plumb.Proofs.VerifierSound
import Plumb.Proofs.RtlFirmware
import Plumb.Proofs.BootToPins
import Plumb.Proofs.StretchProofs
import Plumb.Proofs.ExactTiming
import Plumb.Proofs.LaneIsolation
import Plumb.Proofs.RtlLaneIsolation
import Plumb.Proofs.RtlEthTx
import Plumb.Proofs.EthFeeder
import Plumb.Timing.Results
import Plumb.Timing.Chip
import Plumb.Timing.SchedChip
import Plumb.Timing.SchedKernel

/-!
# Formal Axiom Audit (`Plumb.Proofs.AxiomAudit`)

Prints the exact axiom footprint of every headline theorem in Plumb (34 theorems including
`LambdaHDL.Proofs.eval_opt`, `plumbDesign_wf`, certified ISA bijection `asm_decode_encode` /
`asm_encode_decode`, IEEE 802.3 CRC-32 universal residue, and direct `PlumbCore` hardware
safety theorems) so CI mechanically verifies ZERO theorems depend on `sorryAx`!
-/

#print axioms LambdaHDL.Proofs.eval_opt
#print axioms Plumb.Proofs.plumbDesign_wf
#print axioms Plumb.Proofs.plumbCore_init_safe
#print axioms Plumb.Proofs.plumbCore_hassert_always_holds
#print axioms Plumb.Proofs.plumbCore_cfgMode_hiz
#print axioms Plumb.Proofs.plumbCore_runMode_cfg_immutable
#print axioms Plumb.Proofs.plumbCore_outputs_eq_spec
#print axioms Plumb.Proofs.plumbCore_streamMode_nonhalting
#print axioms Plumb.Asm.asm_decode_encode
#print axioms Plumb.Asm.asm_encode_decode
#print axioms Plumb.Concrete.concrete_cap_sound
#print axioms Plumb.Concrete.concrete_fits_imem
#print axioms Plumb.Concrete.concrete_uartTx_compiles
#print axioms Plumb.Concrete.concrete_uartTx_rom_exact
#print axioms Plumb.Concrete.concrete_rejects_missing_pins
#print axioms Plumb.Concrete.concrete_spiMaster_compiles
#print axioms Plumb.Concrete.concrete_spiMaster_rom_exact
#print axioms Plumb.Concrete.concrete_i2cMaster_compiles
#print axioms Plumb.Concrete.concrete_i2cMaster_rom_exact
#print axioms Plumb.Concrete.concrete_ws2812_compiles
#print axioms Plumb.Concrete.concrete_ws2812_rom_exact
#print axioms Plumb.Proofs.route16Expr_eq_spec
#print axioms Plumb.Proofs.mux16Expr_eq_chain
#print axioms Plumb.Proofs.route16_identity
#print axioms Plumb.Proofs.setSel64_readback
#print axioms Plumb.Proofs.eventXbarExpr_eq_spec
#print axioms Plumb.Proofs.codecStepExpr_eq_spec
#print axioms Plumb.Proofs.plumbCodecMod_eq_spec
#print axioms Plumb.Proofs.nrzi_decode_encode
#print axioms Plumb.Proofs.usb_crc5_zero_token
#print axioms Plumb.Proofs.usb_crc16_universal_residue
#print axioms Plumb.Proofs.eth_crc32_universal_residue
#print axioms Plumb.Proofs.usb_bitstuff_after_six_ones
#print axioms Plumb.Proofs.bitstuff_disabled_never
#print axioms Plumb.Proofs.manchester_codec_two_step
#print axioms Plumb.Proofs.manchester_crc32_single_step
#print axioms Plumb.Proofs.rxFifoStepExpr_eq_spec
#print axioms Plumb.Proofs.stepRxFifo_cnt_le_4
#print axioms Plumb.Proofs.stepRxFifo_fifo_ordering
#print axioms Plumb.Proofs.laneStepExpr_eq_spec
#print axioms Plumb.Proofs.laneStepExpr_eq_chain
#print axioms Plumb.Proofs.plumbLaneMod_eq_spec
#print axioms Plumb.Proofs.delay_preserves_state
#print axioms Plumb.Proofs.uartTx_waveform_exact
#print axioms Plumb.Proofs.spiMaster_waveform_exact
#print axioms Plumb.Proofs.mitm_event_trigger_exact
#print axioms Plumb.Proofs.uartRx_waveform_exact
#print axioms Plumb.Proofs.i2cMaster_waveform_exact
#print axioms Plumb.Proofs.ws2812b_pulse_width_exact
#print axioms Plumb.Proofs.chipOutputs_cfgMode_hiz
#print axioms Plumb.Proofs.stepChip_reset_safe
#print axioms Plumb.Proofs.stepChip_runMode_imem_xbar_immutable
#print axioms Plumb.Proofs.stepChip_disabled_lanes_isolated

-- Shipped firmware (`Plumb.Proofs.ShippedFirmware`): the programs in firmware/programs/
#print axioms Plumb.Proofs.uartTx_frame
#print axioms Plumb.Proofs.uartTx_idle
#print axioms Plumb.Proofs.uartTx_boot
#print axioms Plumb.Proofs.uartTx_frames
#print axioms Plumb.Proofs.uartRx_idle
#print axioms Plumb.Proofs.uartRx_frame
#print axioms Plumb.Proofs.uartRx_idle_n
#print axioms Plumb.Proofs.uartRx_ready_by
#print axioms Plumb.Proofs.uartRx_back_to_back
#print axioms Plumb.Proofs.spiMaster_frame
#print axioms Plumb.Proofs.spiMaster_idle
#print axioms Plumb.Proofs.spiMaster_boot
#print axioms Plumb.Proofs.i2cMaster_frame
#print axioms Plumb.Proofs.i2cMaster_idle
#print axioms Plumb.Proofs.i2cMaster_boot
#print axioms Plumb.Proofs.ws2812Tx_frame
#print axioms Plumb.Proofs.ws2812Tx_idle
#print axioms Plumb.Proofs.ws2812Tx_boot
#print axioms Plumb.Proofs.ws_cell_latch
#print axioms Plumb.Proofs.ws_bytes
#print axioms Plumb.Proofs.i2c_cell
#print axioms Plumb.Proofs.i2c_tail
#print axioms Plumb.Firmware.runF_wait
#print axioms Plumb.Firmware.trace_append
#print axioms Plumb.Firmware.runF_add
-- SWD host (`Plumb.Proofs.SwdHost`, firmware/programs/swd_host.pasm)
#print axioms Plumb.Proofs.swd_boot
#print axioms Plumb.Proofs.swd_idle
#print axioms Plumb.Proofs.swd_write_byte
#print axioms Plumb.Proofs.swd_raw_frame
#print axioms Plumb.Proofs.swd_turnaround_ack
#print axioms Plumb.Proofs.swd_data_byte
#print axioms Plumb.Proofs.swd_data_idle
#print axioms Plumb.Proofs.swd_parity
#print axioms Plumb.Proofs.swd_tail
#print axioms Plumb.Proofs.swd_read_frame
#print axioms Plumb.Proofs.swd_read_fail
-- Shipped firmware on the whole chip (stepChip / chipOutputs)
#print axioms Plumb.Proofs.chip_lane0_eq_runF
#print axioms Plumb.Proofs.chip_uo_eq_runF
#print axioms Plumb.Proofs.chip_uartTx_frame
#print axioms Plumb.Proofs.chip_uartTx_frames
#print axioms Plumb.Proofs.chip_uartTx_pop
#print axioms Plumb.Proofs.chip_uartRx_frame
#print axioms Plumb.Proofs.chip_spiMaster_frame
#print axioms Plumb.Proofs.chip_ws2812Tx_frame
#print axioms Plumb.Proofs.Chip.init_rel
#print axioms Plumb.Proofs.Chip.chip_step_rel
#print axioms Plumb.Proofs.Chip.chip_step_rel_eth
#print axioms Plumb.Proofs.Chip.chip_step_outputs
#print axioms Plumb.Proofs.Chip.init_rel_eth
#print axioms Plumb.Proofs.Chip.run_rel
#print axioms Plumb.Proofs.Chip.run_rel_eth
#print axioms Plumb.Proofs.EthTx.eth_child
#print axioms Plumb.Proofs.EthTx.ethTxNext_off
#print axioms Plumb.Proofs.EthTx.chipOutputsEth_off
-- 10BASE-T serializer behaviour, enabled (EthTxTiming, EthTxPins, RtlEthTx)
#print axioms Plumb.Proofs.EthTx.ethTxStep_run
#print axioms Plumb.Proofs.EthTx.bit_cell
#print axioms Plumb.Proofs.EthTx.bit_cell_10M
#print axioms Plumb.Proofs.EthTx.start_bitStart
#print axioms Plumb.Proofs.EthTx.chipRunEth_chip
#print axioms Plumb.Proofs.EthTx.chipRunEth_eth
#print axioms Plumb.Proofs.EthTx.pin_eth
#print axioms Plumb.Proofs.RtlEth.rtl_pins_eth
#print axioms Plumb.Proofs.RtlEth.rtl_pin_eth
#print axioms Plumb.Proofs.RtlEth.rtl_pin_free
#print axioms Plumb.Proofs.RtlEth.rtl_eth_bit_cell
#print axioms Plumb.Proofs.RtlEth.rtl_eth_bit_10M
-- 10BASE-T whole-frame emission (EthTxFrame, RtlEthTx)
#print axioms Plumb.Proofs.EthTx.crc32_check
#print axioms Plumb.Proofs.EthTx.ethCrcStep_eq_crcStep32
#print axioms Plumb.Proofs.EthTx.byte_run
#print axioms Plumb.Proofs.EthTx.idl_all
#print axioms Plumb.Proofs.EthTx.frame_emission
#print axioms Plumb.Proofs.EthTx.SchedHyp.frame
#print axioms Plumb.Proofs.RtlEth.rtl_eth_drive
#print axioms Plumb.Proofs.RtlEth.rtl_eth_frame
-- HOST_TX cadence checker and the shipped 10BASE-T feeder end to end (HostTx, EthFeeder)
#print axioms Plumb.Timing.astepX_sound
#print axioms Plumb.Timing.checkHostTx_sound
#print axioms Plumb.Proofs.EthFeeder.feeder_hostTx
#print axioms Plumb.Proofs.EthFeeder.chip_hostTx_push
#print axioms Plumb.Proofs.EthFeeder.sched_implies_SchedHyp
#print axioms Plumb.Proofs.EthFeeder.feeder_schedHyp
#print axioms Plumb.Proofs.EthFeeder.rtl_eth_feeder_frame
#print axioms Plumb.Proofs.RtlFirmware.rtl_uo_lane0_bit
#print axioms Plumb.Proofs.Chip.chip_refines
#print axioms Plumb.Proofs.Chip.chip_outputs_refine
-- On-chip load-time program checker (`Plumb.Proofs.VerifierSound`)
#print axioms Plumb.Proofs.ckStepExpr_eval
#print axioms Plumb.Proofs.Verifier.checkProgram_iff
#print axioms Plumb.Proofs.Verifier.stepLane_pc
#print axioms Plumb.Proofs.Verifier.safe_pc_in_bounds
#print axioms Plumb.Proofs.Verifier.chip_safe_run
#print axioms Plumb.Proofs.Verifier.chip_runs_only_checked
#print axioms Plumb.Proofs.Verifier.chip_rejected_lane_idle
#print axioms Plumb.Proofs.Verifier.rtl_checker_matches
#print axioms Plumb.Proofs.Verifier.rtl_runs_only_checked
#print axioms Plumb.Proofs.Verifier.rtl_rejected_lane_idle
-- Firmware to the RTL's pins (whole-chip refinement composed with the chip-level firmware proofs)
#print axioms Plumb.Proofs.RtlFirmware.rtl_uo_eq
#print axioms Plumb.Proofs.RtlFirmware.rtl_uartTx_frame
-- From power-on reset: host SPI load stream, boot, then the UART frame on the RTL pin
#print axioms Plumb.Proofs.BootToPins.frame_step
#print axioms Plumb.Proofs.BootToPins.load_program
#print axioms Plumb.Proofs.BootToPins.rtl_load_program
#print axioms Plumb.Proofs.BootToPins.uartTx_load
#print axioms Plumb.Proofs.BootToPins.chip_uartTx_boot
#print axioms Plumb.Proofs.BootToPins.chip_uartTx_from_reset
#print axioms Plumb.Proofs.BootToPins.rtl_uartTx_boot_line
#print axioms Plumb.Proofs.BootToPins.rtl_uartTx_from_reset
-- Ethernet TX (shipped eth_10baset_stream_tx), 1 Mbit/s Manchester at 50 MHz
#print axioms Plumb.Proofs.Stretch.eth_tx_data_bit
#print axioms Plumb.Proofs.Stretch.eth_tx_last_bit_next_byte
#print axioms Plumb.Proofs.Stretch.eth_tx_frame_end
#print axioms Plumb.Proofs.Stretch.eth_tx_done_forever
#print axioms Plumb.Proofs.RtlFirmware.rtl_spiMaster_frame
#print axioms Plumb.Proofs.RtlFirmware.rtl_ws2812Tx_frame
#print axioms Plumb.Proofs.RtlFirmware.rtl_uartRx_frame
-- Every program: exact straight-line block timing (`Plumb.Proofs.ExactTiming`)
#print axioms Plumb.Proofs.ExactTiming.step_straight
#print axioms Plumb.Proofs.ExactTiming.block_exact_timing
#print axioms Plumb.Proofs.ExactTiming.block_duration
-- Every program: lane timing isolation on the chip model (`Plumb.Proofs.LaneIsolation`)
#print axioms Plumb.Proofs.LaneIsolation.stepChip_local
#print axioms Plumb.Proofs.LaneIsolation.lane_trajectory
#print axioms Plumb.Proofs.LaneIsolation.lane_noninterference
#print axioms Plumb.Proofs.LaneIsolation.lane_noninterference_same_inputs
#print axioms Plumb.Proofs.LaneIsolation.lane_isolated_without_shared
#print axioms Plumb.Proofs.LaneIsolation.sharedCodec_winner
#print axioms Plumb.Proofs.LaneIsolation.codec_collision
#print axioms Plumb.Proofs.LaneIsolation.codec_never_stalls
#print axioms Plumb.Proofs.LaneIsolation.pin_from_lane
#print axioms Plumb.Proofs.LaneIsolation.chip_block_exact_timing
-- Every program, on the PlumbCore RTL from reset (`Plumb.Proofs.RtlLaneIsolation`)
#print axioms Plumb.Proofs.RtlLane.rtl_lane_noninterference
#print axioms Plumb.Proofs.RtlLane.rtl_lane_isolated_without_shared
#print axioms Plumb.Proofs.RtlLane.rtl_codec_winner
#print axioms Plumb.Proofs.RtlLane.rtl_block_exact_timing
-- Verified timing checker (`Plumb.Timing`): soundness for every program, results by `decide`.
-- These, and their chip/RTL corollaries, use only propext / Classical.choice / Quot.sound.
#print axioms Plumb.Timing.astep_sound
#print axioms Plumb.Timing.seg_sound
#print axioms Plumb.Timing.analyzeRx_sound
#print axioms Plumb.Timing.checkRx_sound
#print axioms Plumb.Timing.checkTx_sound
#print axioms Plumb.Timing.uartRx_schedule
#print axioms Plumb.Timing.uartRx_ok
#print axioms Plumb.Timing.uartRx_b2b_by_checker
#print axioms Plumb.Timing.uartRx_catches_next_start
#print axioms Plumb.Timing.uartRx8_ok_8_85
#print axioms Plumb.Timing.uartRx8_fails_any_fast
#print axioms Plumb.Timing.uartRx8_misses_next_start
#print axioms Plumb.Timing.uartTx_ok
#print axioms Plumb.Timing.uartTx_frame_by_checker
#print axioms Plumb.Timing.chip_checkRx_sound
#print axioms Plumb.Timing.rtl_checkRx_ready
#print axioms Plumb.Timing.chip_checkTx_sound
#print axioms Plumb.Timing.rtl_checkTx_sound
-- Edge schedules with control flow, for every program (`Plumb.Timing.Sched`, `SchedChip`).
-- All on propext / Classical.choice / Quot.sound only (chip_refines is kernel-only).
#print axioms Plumb.Timing.asucc_sound
#print axioms Plumb.Timing.pins_hold
#print axioms Plumb.Timing.cert_sound
#print axioms Plumb.Timing.clock_bounded
#print axioms Plumb.Timing.sched_edge
#print axioms Plumb.Timing.cert_from_reset
#print axioms Plumb.Timing.chip_cert_sound
#print axioms Plumb.Timing.chip_sched_edge
#print axioms Plumb.Timing.rtl_cert_sound
#print axioms Plumb.Timing.rtl_sched_edge
#print axioms Plumb.Timing.cert_soundG
#print axioms Plumb.Timing.sched_edgeG
#print axioms Plumb.Timing.cert_from_resetG
#print axioms Plumb.Timing.checkProgramC_ok
-- The kernel-checked certificates of the shipped programs: `make timing-kernel`.
