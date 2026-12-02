import Plumb.Proofs.ChipRefinement
import Plumb.Proofs.ChipFirmware

/-!
# Firmware to RTL pins (`Plumb.Proofs.RtlFirmware`)

Composes the whole-chip refinement (`Plumb.Proofs.Chip`: the `PlumbCore` RTL refines `stepChip`)
with the shipped-firmware theorems lifted to `stepChip` (`Plumb.Proofs.ChipFirmware`). The result
is stated about the LambdaHDL design `plumbDesign` itself: its `uo_out` port, cycle by cycle.
-/

namespace Plumb.Proofs.RtlFirmware

open LambdaHDL Plumb.Spec Plumb.RTL Plumb.Firmware Plumb.Proofs Plumb.Proofs.Chip

/-- The `PlumbCore` RTL after `n` cycles, feeding cycle `k` the inputs `ins k` (same indexing as
    `chipRun`). -/
noncomputable def rtlRunN : (Nat → BitVec 8 × BitVec 8) → ModState → Nat → ModState
  | _, m, 0 => m
  | ins, m, n + 1 => rtlRunN (fun k => ins (k + 1)) (stepDesign plumbDesign m (inEnvOf (ins 0).1 (ins 0).2)).1 n

/-- The RTL's output ports during cycle `t` (state after `t` cycles, inputs `ins t`). -/
noncomputable def rtlOut (ins : Nat → BitVec 8 × BitVec 8) (m : ModState) (t : Nat) : HEnv :=
  (stepDesign plumbDesign (rtlRunN ins m t) (inEnvOf (ins t).1 (ins t).2)).2

theorem run_rel_N (ins : Nat → BitVec 8 × BitVec 8) (s : ChipState) (m : ModState)
    (hR : Rel s m) (n : Nat) : Rel (chipRun ins s n) (rtlRunN ins m n) := by
  induction n generalizing ins s m with
  | zero => exact hR
  | succ n ih => exact ih _ _ _ (chip_step_rel hR (ins 0).1 (ins 0).2)

/-- On every cycle, the RTL's `uo_out` equals the spec chip's `uo_out` in run mode. -/
theorem rtl_uo_eq (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (s : ChipState) (m : ModState) (hR : Rel s m) (t : Nat) :
    (rtlOut ins m t).bvs 8 "uo_out" = (chipOutputs (chipRun ins s t) false).uoOut := by
  have h := (chip_step_outputs (run_rel_N ins s m hR t) (ins t).1 (ins t).2).1
  have hc : Sig.cfgMode (ins t).1 = false := by
    have := hrun t; unfold runMode at this; simp [Sig.cfgMode, this]
  rw [hc] at h
  rw [rtlOut]
  exact h

/-- **UART TX from firmware to the RTL's pin.** Take any RTL state related to a spec state in
    which `uart_tx` (the shipped program) is loaded in lane 0 at its loop head with the reset
    crossbars, and byte `b` is at the head of FIFO 0. If the chip stays in run mode, then on every
    cycle `t ≤ 85` bit 0 of the `PlumbCore` design's `uo_out` port is `uartTxWave b t`: START,
    the eight bits of `b` LSB first at 8 cycles per bit, STOP. Whatever the other lanes and pins
    do. -/
theorem rtl_uartTx_frame (b : BitVec 8) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (s : ChipState) (m : ModState) (hR : Rel s m)
    (hs : chipUartTxReady s) (hhead : rxFifoHead s.fifo0 = b) (hvld : rxFifoValid s.fifo0 = 1#1) :
    ∀ t, t ≤ 85 → BitVec.extractLsb' 0 1 ((rtlOut ins m t).bvs 8 "uo_out") = uartTxWave b t := by
  intro t ht
  rw [rtl_uo_eq ins hrun s m hR t]
  exact (chip_uartTx_frame b ins hrun s hs hhead hvld).1 t ht

end Plumb.Proofs.RtlFirmware
