import Plumb.Proofs.CrossbarProofs
import Plumb.Proofs.CodecProofs
import Plumb.Proofs.LaneProofs
import Plumb.Proofs.FirmwareProofs
import Plumb.Proofs.SystemProofs

/-!
# Formal Axiom Audit (`Plumb.Proofs.AxiomAudit`)

Prints the exact axiom footprint of every headline theorem in Plumb so CI can
mechanically verify that ZERO theorems depend on `sorryAx` or custom axioms.
-/

#print axioms Plumb.Proofs.route16Sig_eq_spec
#print axioms Plumb.Proofs.route16_identity
#print axioms Plumb.Proofs.setSel64_readback
#print axioms Plumb.Proofs.eventXbarSig_eq_spec
#print axioms Plumb.Proofs.codecStepSig_eq_spec
#print axioms Plumb.Proofs.plumbCodec_eq_spec
#print axioms Plumb.Proofs.nrzi_decode_encode
#print axioms Plumb.Proofs.usb_crc5_zero_token
#print axioms Plumb.Proofs.usb_crc16_universal_residue
#print axioms Plumb.Proofs.usb_bitstuff_after_six_ones
#print axioms Plumb.Proofs.manchester_codec_two_step
#print axioms Plumb.Proofs.laneStepSig_eq_spec
#print axioms Plumb.Proofs.plumbLane_eq_spec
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
