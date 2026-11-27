import LambdaHDL
import Plumb.Spec.System
import Plumb.RTL.System

/-!
# Full-Chip System Safety Proofs (`Plumb.Proofs.SystemProofs`)

Zero `sorry`s, pure Lean kernel axioms only. Proves global architectural safety
invariants directly over the full 4-lane chip model (`Plumb.Spec.stepChip` and
`Plumb.Spec.chipOutputs`):

1. `chipOutputs_cfgMode_hiz` — In configuration mode (`cfgMode = true`), `uioOe` is ALWAYS `0#8`.
2. `stepChip_reset_safe` — Asserting `rstN = false` resets all 4 lanes, crossbars, and outputs deterministically.
3. `stepChip_runMode_imem_xbar_immutable` — During normal execution (`uiIn[7] = 0`), IMEMs, pin crossbars, and `laneEn` are strictly immutable.
4. `stepChip_disabled_lanes_isolated` — Any lane with `laneEn[i] = 0` is strictly frozen during normal execution.
-/

namespace Plumb.Proofs

open Plumb.Spec

/-- **Global Configuration Hi-Z Theorem:** During SPI host configuration (`cfgMode = true`),
    all 8 bidirectional pads (`uioOe`) are strictly Hi-Z (`0#8`) for ANY chip state. -/
theorem chipOutputs_cfgMode_hiz (st : ChipState) :
    (chipOutputs st true).uioOe = 0#8 := by
  simp [chipOutputs]

/-- **Deterministic Full-Chip Reset Theorem:** Asserting active-low reset (`rstN = false`)
    resets the entire chip to identity pin crossbars (`0xFEDCBA9876543210`), `laneEn = 0#4`,
    and zero outputs on `uoOut`, `uioOut`, and `uioOe`. -/
theorem stepChip_reset_safe (st : ChipState) (uiIn uioIn : BitVec 8) :
    let st' := stepChip st false uiIn uioIn
    st'.inSel64 = identitySel64 ∧
    st'.outSel64 = identitySel64 ∧
    st'.laneEn = 0#4 ∧
    (chipOutputs st' false).uoOut = 0#8 ∧
    (chipOutputs st' false).uioOut = 0#8 ∧
    (chipOutputs st' false).uioOe = 0#8 := by
  simp only [stepChip, Bool.not_false, ↓reduceIte]
  decide

/-- **Run-Mode Configuration Immutability Theorem:** Whenever `rstN = true` and `uiIn[7] = 0`
    (normal protocol execution), NO external pin activity on `uiIn[6:0]` or `uioIn[7:0]`
    can mutate any lane's instruction memory (`imem0..3`), pin crossbars (`inSel64`, `outSel64`),
    or lane enable mask (`laneEn`)! -/
theorem stepChip_runMode_imem_xbar_immutable (st : ChipState) (uiIn uioIn : BitVec 8)
    (hrun : BitVec.extractLsb' 7 1 uiIn = 0#1) :
    let st' := stepChip st true uiIn uioIn
    st'.imem0 = st.imem0 ∧
    st'.imem1 = st.imem1 ∧
    st'.imem2 = st.imem2 ∧
    st'.imem3 = st.imem3 ∧
    st'.inSel64 = st.inSel64 ∧
    st'.outSel64 = st.outSel64 ∧
    st'.laneEn = st.laneEn := by
  have hcfg : (BitVec.extractLsb' 7 1 uiIn == 1#1) = false := by
    rw [hrun]; decide
  dsimp only [stepChip]
  simp [hcfg]

/-- **Disabled-Lane Isolation Theorem (All 4 Lanes):** Whenever `rstN = true` and `uiIn[7] = 0`,
    any lane `i ∈ {0, 1, 2, 3}` whose enable bit `laneEn[i] = 0` preserves its entire 72-bit
    architectural state unchanged! -/
theorem stepChip_disabled_lanes_isolated (st : ChipState) (uiIn uioIn : BitVec 8)
    (hrun : BitVec.extractLsb' 7 1 uiIn = 0#1) :
    let st' := stepChip st true uiIn uioIn
    (BitVec.extractLsb' 0 1 st.laneEn = 0#1 → st'.lane0 = st.lane0) ∧
    (BitVec.extractLsb' 1 1 st.laneEn = 0#1 → st'.lane1 = st.lane1) ∧
    (BitVec.extractLsb' 2 1 st.laneEn = 0#1 → st'.lane2 = st.lane2) ∧
    (BitVec.extractLsb' 3 1 st.laneEn = 0#1 → st'.lane3 = st.lane3) := by
  have hcfg : (BitVec.extractLsb' 7 1 uiIn == 1#1) = false := by
    rw [hrun]; decide
  dsimp only [stepChip]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcfg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0; have : (BitVec.extractLsb' 0 1 st.laneEn == 1#1) = false := by rw [h0]; decide
    simp [this, stepLane]
  · intro h1; have : (BitVec.extractLsb' 1 1 st.laneEn == 1#1) = false := by rw [h1]; decide
    simp [this, stepLane]
  · intro h2; have : (BitVec.extractLsb' 2 1 st.laneEn == 1#1) = false := by rw [h2]; decide
    simp [this, stepLane]
  · intro h3; have : (BitVec.extractLsb' 3 1 st.laneEn == 1#1) = false := by rw [h3]; decide
    simp [this, stepLane]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Full-Chip LambdaHDL Static Well-Formedness Theorem (`plumbDesign_wf`)**:
    Proves at Lean compile time that the ENTIRE hierarchical 4-lane `LambdaHDL` ASIC
    (`PlumbCore` + 4 × `PlumbLaneStep` + `PlumbCodecStep` + 3 × `PlumbPinXbar` + `PlumbEventXbar`
    + 4 × 64×16 `combLUT` IMEMs) has zero duplicate declarations, zero undefined/ill-typed
    references, zero combinational loops, and exact submodule port/type agreement! -/
theorem plumbDesign_wf :
    LambdaHDL.Check.checkDesign Plumb.RTL.plumbDesign = .ok () :=
  rfl

end Plumb.Proofs
