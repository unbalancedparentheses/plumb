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

open LambdaHDL

/-- **Direct LambdaHDL Hardware Reset Initialization Theorem (`plumbCore_init_safe`):**
    Proves directly on `LambdaHDL.initDesignState Plumb.RTL.plumbDesign` that all 4 lanes
    initialize to `0#72`, both 16×16 pin crossbars initialize to `identitySel64`, `lane_en`
    initializes to `0#4`, and the 80-bit shared codec initializes to `initCodecBits`. -/
theorem plumbCore_init_safe :
    let st0 := initDesignState Plumb.RTL.plumbDesign
    st0.regs.bvs 72 "lane0_st" = 0#72 ∧
    st0.regs.bvs 72 "lane1_st" = 0#72 ∧
    st0.regs.bvs 72 "lane2_st" = 0#72 ∧
    st0.regs.bvs 72 "lane3_st" = 0#72 ∧
    st0.regs.bvs 80 "codec_st" = Plumb.RTL.initCodecBits ∧
    st0.regs.bvs 64 "in_sel64" = identitySel64 ∧
    st0.regs.bvs 64 "out_sel64" = identitySel64 ∧
    st0.regs.bvs 4  "lane_en" = 0#4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Direct LambdaHDL Hardware Assertion Soundness Theorem (`plumbCore_hassert_always_holds`):**
    Proves for EVERY combinational environment `env : HEnv` that `PlumbCore`'s embedded
    `HAssert` (`cfg_mode_hiz`) ALWAYS evaluates to `true` — the hardware `$fatal` assertion
    is mathematically unreachable! -/
theorem plumbCore_hassert_always_holds (env : HEnv) :
    checkModuleAsserts Plumb.RTL.plumbCoreMod env = [] := by
  simp only [checkModuleAsserts, Plumb.RTL.plumbCoreMod, List.filterMap,
             Complement.complement, HOr.hOr, OrOp.or, HExpr.bitRef, HExpr.bvRef,
             HExpr.eval, HEnv.lookup]
  cases env.bits "cfg_mode" <;> simp

/-- **Direct LambdaHDL Top-Level Output Safety Theorem (`plumbCore_cfgMode_hiz`):**
    Proves directly on the `LambdaHDL` `PlumbCore` output assigner (which emits `src/PlumbCore.sv`)
    that whenever `cfg_mode = true`, `uio_oe` is ALWAYS `0#8` for EVERY chip state! -/
theorem plumbCore_cfgMode_hiz (readEnv : HEnv)
    (hcfg : readEnv.bits "cfg_mode" = true) :
    (Plumb.RTL.plumbCoreMod.outputs.foldl
      (fun (env : HEnv) (o : OutAssign) => env.setVal (t := o.ty) o.name (o.expr.eval readEnv))
      HEnv.empty).bvs 8 "uio_oe" = 0#8 := by
  simp [Plumb.RTL.plumbCoreMod, List.foldl, HEnv.setVal, HEnv.setBV, HExpr.eval, HEnv.lookup, hcfg]

/-- **Direct LambdaHDL Guarded-Rule Config Immutability Theorem (`plumbCore_runMode_cfg_immutable`):**
    Proves directly on `PlumbCore`'s priority-ordered Guarded Atomic Rules (`HRule` list in
    `src/PlumbCore.sv`) that whenever `cfg_mode = false` and `cfg_rising = false` and
    `cfg_commit = false` and `soft_rst = false`, stepping ALL 10 rules preserves `in_sel64`,
    `out_sel64`, and `lane_en` strictly unchanged! -/
theorem plumbCore_runMode_cfg_immutable (readEnv stateEnv : HEnv)
    (hcfg : readEnv.bits "cfg_mode" = false)
    (hcom : readEnv.bits "cfg_commit" = false)
    (hsrst : readEnv.bits "soft_rst" = false) :
    let nextRegs := Plumb.RTL.plumbCoreMod.rules.foldl (stepRule readEnv) stateEnv
    nextRegs.bvs 64 "in_sel64" = stateEnv.bvs 64 "in_sel64" ∧
    nextRegs.bvs 64 "out_sel64" = stateEnv.bvs 64 "out_sel64" ∧
    nextRegs.bvs 4  "lane_en" = stateEnv.bvs 4 "lane_en" ∧
    nextRegs.bits   "stream_en" = stateEnv.bits "stream_en" := by
  cases hspi : readEnv.bits "spi_active" <;>
  cases hrise : readEnv.bits "cfg_rising" <;>
  cases hwd : readEnv.bits "word_done" <;>
  cases hcnt : (readEnv.bvs 5 "cfg_bit_cnt" == 31#5) <;>
  (simp only [Plumb.RTL.plumbCoreMod, List.foldl, stepRule, RegUpdate.apply,
              Complement.complement, HAnd.hAnd, HOr.hOr, AndOp.and, OrOp.or,
              HExpr.bitRef, HExpr.bvRef, HExpr.eval, HEnv.lookup,
              hcfg, hcom, hsrst, hspi, hrise, hwd, hcnt,
              Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
              Bool.false_eq_true, ↓reduceIte,
              HEnv.setVal, HEnv.setBV, HEnv.setBit]
   simp)

end Plumb.Proofs
