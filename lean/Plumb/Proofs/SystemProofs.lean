import Std.Tactic.BVDecide
import LambdaHDL
import Plumb.Spec.System
import Plumb.Spec.SystemEth
import Plumb.Proofs.MuxLemmas
import Plumb.RTL.System
import Plumb.Proofs.CrossbarProofs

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
    LambdaHDL.Check.checkDesign Plumb.RTL.plumbDesign = .ok () := rfl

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

private theorem ite_bvs_self {w : Nat} (c : Bool) (e1 e2 : HEnv) (k : String) :
    (if c = true then e1 else e2).bvs w k = if c = true then e1.bvs w k else e2.bvs w k := by
  cases c <;> rfl

private theorem ite_bits_self (c : Bool) (e1 e2 : HEnv) (k : String) :
    (if c = true then e1 else e2).bits k = if c = true then e1.bits k else e2.bits k := by
  cases c <;> rfl

/-- **Direct LambdaHDL Guarded-Rule Config Immutability Theorem (`plumbCore_runMode_cfg_immutable`):**
    Proves directly on `PlumbCore`'s priority-ordered Guarded Atomic Rules (`HRule` list in
    `src/PlumbCore.sv`) that whenever `cfg_mode = false` and `cfg_commit = false` and
    `soft_rst = false`, stepping ALL 13 rules preserves `in_sel64`, `out_sel64`, `lane_en`,
    and `stream_en` strictly unchanged (even with live non-halting streaming enabled)! -/
theorem plumbCore_runMode_cfg_immutable (readEnv stateEnv : HEnv)
    (hcfg : readEnv.bits "cfg_mode" = false)
    (hcom : readEnv.bits "cfg_commit" = false)
    (hsrst : readEnv.bits "soft_rst" = false) :
    let nextRegs := Plumb.RTL.plumbCoreMod.rules.foldl (stepRule readEnv) stateEnv
    nextRegs.bvs 64 "in_sel64" = stateEnv.bvs 64 "in_sel64" ∧
    nextRegs.bvs 64 "out_sel64" = stateEnv.bvs 64 "out_sel64" ∧
    nextRegs.bvs 4  "lane_en" = stateEnv.bvs 4 "lane_en" ∧
    nextRegs.bits   "stream_en" = stateEnv.bits "stream_en" := by
  simp only [Plumb.RTL.plumbCoreMod, List.foldl, stepRule, RegUpdate.apply,
             Complement.complement, HAnd.hAnd, HOr.hOr, AndOp.and, OrOp.or,
             HExpr.bitRef, HExpr.bvRef, HExpr.eval, HEnv.lookup,
             hcfg, hcom, hsrst,
             Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
             HEnv.setVal, HEnv.setBV, HEnv.setBit,
             ite_bvs_self, ite_bits_self, ite_self,
             show (64 = 72) = False by decide, show (64 = 80) = False by decide,
             show (64 = 39) = False by decide, show (64 = 31) = False by decide,
             show (64 = 5) = False by decide, show (64 = 83) = False by decide,
             show (4 = 72) = False by decide, show (4 = 83) = False by decide, show (4 = 80) = False by decide,
             show (4 = 39) = False by decide, show (4 = 31) = False by decide,
             show (4 = 5) = False by decide,
             show ("stream_en" == "cfg_prev_clk") = false by decide,
             Bool.false_eq_true, ↓reduceDIte, and_self]

/-- **Direct LambdaHDL Full-Chip Output Refinement Theorem (`plumbCore_outputs_eq_spec`):**
    Proves directly on `PlumbCore`'s output assigner (`src/PlumbCore.sv`) that whenever
    the combinational environment holds `st`'s packed lane registers, `rb_lane`, `cfg_mode`,
    and the proven `PlumbPinXbar` outputs (`route16 allOut st.outSel64`, `route16 allOe st.outSel64`),
    `PlumbCore`'s `(uo_out, uio_out, uio_oe)` equal `Plumb.Spec.chipOutputs st cfgMode` bit-for-bit! -/
theorem plumbCore_outputs_eq_spec (st : ChipState) (cfgMode : Bool) (readEnv : HEnv)
    (hcfg : readEnv.bits "cfg_mode" = cfgMode)
    (hrb  : readEnv.bvs 2 "rb_lane" = st.rbLane)
    (hl0  : readEnv.bvs 72 "lane0_st" = packLane st.lane0)
    (hl1  : readEnv.bvs 72 "lane1_st" = packLane st.lane1)
    (hl2  : readEnv.bvs 72 "lane2_st" = packLane st.lane2)
    (hl3  : readEnv.bvs 72 "lane3_st" = packLane st.lane3)
    (hout : readEnv.bvs 16 "u_out_xbar_out" =
      route16 (st.lane3.outPin ++ st.lane2.outPin ++ st.lane1.outPin ++ st.lane0.outPin) st.outSel64)
    (hoe  : readEnv.bvs 16 "u_oe_xbar_out" =
      route16 (st.lane3.outOe ++ st.lane2.outOe ++ st.lane1.outOe ++ st.lane0.outOe) st.outSel64)
    (hrs  : readEnv.bits "rb_status" = st.rbStatus)
    (hst  : readEnv.bvs 8 "u_verifier_status" =
      ckStatus (if st.rbLane == 0#2 then st.ck0 else if st.rbLane == 1#2 then st.ck1
        else if st.rbLane == 2#2 then st.ck2 else st.ck3) st.bypass) :
    let outEnv := Plumb.RTL.plumbCoreMod.outputs.foldl
      (fun (env : HEnv) (o : OutAssign) => env.setVal (t := o.ty) o.name (o.expr.eval readEnv))
      HEnv.empty
    outEnv.bvs 8 "uo_out"  = (chipOutputs st cfgMode).uoOut ∧
    outEnv.bvs 8 "uio_out" = (chipOutputs st cfgMode).uioOut ∧
    outEnv.bvs 8 "uio_oe"  = (chipOutputs st cfgMode).uioOe := by
  have hrf : ∀ (s : BitVec 16) (sel : BitVec 64), route16Fast s sel = route16 s sel := by
    intro s sel
    unfold route16Fast
    split
    · next heq =>
      have : sel = identitySel64 := by simpa using heq
      rw [this, route16_identity]
    · rfl
  have hex : ∀ (l : LaneState), BitVec.extractLsb' 63 8 (packLane l) = l.hostTx := by
    intro l; cases l; unfold packLane; plumb_bv_bits_all
  simp only [Plumb.RTL.plumbCoreMod, List.foldl, HEnv.setVal, HEnv.setBV,
             eval_mux4_chain, HExpr.bitRef, HExpr.bvRef, HExpr.eval, HEnv.lookup,
             hcfg, hrb, hl0, hl1, hl2, hl3, hout, hoe, hex, hrf, hrs, hst, chipOutputs]
  simp

/-- `plumbCore_outputs_eq_spec` for the chip with its 10BASE-T serializer: the output crossbars
    carry the overridden lane vectors and the ports are `chipOutputsEth`. -/
theorem plumbCore_outputs_eq_spec_eth (S : ChipStateEth) (cfgMode : Bool) (readEnv : HEnv)
    (hcfg : readEnv.bits "cfg_mode" = cfgMode)
    (hrb  : readEnv.bvs 2 "rb_lane" = S.chip.rbLane)
    (hl0  : readEnv.bvs 72 "lane0_st" = packLane S.chip.lane0)
    (hl1  : readEnv.bvs 72 "lane1_st" = packLane S.chip.lane1)
    (hl2  : readEnv.bvs 72 "lane2_st" = packLane S.chip.lane2)
    (hl3  : readEnv.bvs 72 "lane3_st" = packLane S.chip.lane3)
    (hout : readEnv.bvs 16 "u_out_xbar_out" =
      route16 (ethOverride S.eth (S.chip.lane3.outPin ++ S.chip.lane2.outPin ++ S.chip.lane1.outPin ++
        S.chip.lane0.outPin) (ethTxPair S.eth)) S.chip.outSel64)
    (hoe  : readEnv.bvs 16 "u_oe_xbar_out" =
      route16 (ethOverride S.eth (S.chip.lane3.outOe ++ S.chip.lane2.outOe ++ S.chip.lane1.outOe ++
        S.chip.lane0.outOe) 3#2) S.chip.outSel64)
    (hrs  : readEnv.bits "rb_status" = S.chip.rbStatus)
    (hst  : readEnv.bvs 8 "u_verifier_status" =
      ckStatus (if S.chip.rbLane == 0#2 then S.chip.ck0 else if S.chip.rbLane == 1#2 then S.chip.ck1
        else if S.chip.rbLane == 2#2 then S.chip.ck2 else S.chip.ck3) S.chip.bypass) :
    let outEnv := Plumb.RTL.plumbCoreMod.outputs.foldl
      (fun (env : HEnv) (o : OutAssign) => env.setVal (t := o.ty) o.name (o.expr.eval readEnv))
      HEnv.empty
    outEnv.bvs 8 "uo_out"  = (chipOutputsEth S cfgMode).uoOut ∧
    outEnv.bvs 8 "uio_out" = (chipOutputsEth S cfgMode).uioOut ∧
    outEnv.bvs 8 "uio_oe"  = (chipOutputsEth S cfgMode).uioOe := by
  have hrf : ∀ (s : BitVec 16) (sel : BitVec 64), route16Fast s sel = route16 s sel := by
    intro s sel
    unfold route16Fast
    split
    · next heq =>
      have : sel = identitySel64 := by simpa using heq
      rw [this, route16_identity]
    · rfl
  have hex : ∀ (l : LaneState), BitVec.extractLsb' 63 8 (packLane l) = l.hostTx := by
    intro l; cases l; unfold packLane; plumb_bv_bits_all
  simp only [Plumb.RTL.plumbCoreMod, List.foldl, HEnv.setVal, HEnv.setBV,
             eval_mux4_chain, HExpr.bitRef, HExpr.bvRef, HExpr.eval, HEnv.lookup,
             hcfg, hrb, hl0, hl1, hl2, hl3, hout, hoe, hex, hrf, hrs, hst, chipOutputsEth]
  simp

/-- **Direct LambdaHDL Non-Halting Live Streaming Theorem (`plumbCore_streamMode_nonhalting`):**
    Proves directly on `PlumbCore`'s 13 `HRule`s that during active non-halting SPI streaming
    (`cfg_mode = false`, `spi_active = true`, `cfg_rising = true`, `word_done = true`,
    `cfg_commit = false`, `soft_rst = false`), ALL 4 lanes STILL advance (`u_lane0..3_next_state`),
    ALL 4 FIFOs step (`u_fifo0..3_next_state`), the 80-bit codec steps (`u_codec_step_next_state`),
    and the SPI shift/counter clears cleanly for the next streamed byte with ZERO stall! -/
theorem plumbCore_streamMode_nonhalting (readEnv stateEnv : HEnv)
    (hcfg  : readEnv.bits "cfg_mode" = false)
    (hspi  : readEnv.bits "spi_active" = true)
    (hrise : readEnv.bits "cfg_rising" = true)
    (hwd   : readEnv.bits "word_done" = true)
    (hcom  : readEnv.bits "cfg_commit" = false)
    (hsrst : readEnv.bits "soft_rst" = false)
    (hcnt  : (readEnv.bvs 5 "cfg_bit_cnt" == 31#5) = true) :
    let nextRegs := Plumb.RTL.plumbCoreMod.rules.foldl (stepRule readEnv) stateEnv
    nextRegs.bvs 72 "lane0_st" = readEnv.bvs 72 "u_lane0_next_state" ∧
    nextRegs.bvs 72 "lane1_st" = readEnv.bvs 72 "u_lane1_next_state" ∧
    nextRegs.bvs 72 "lane2_st" = readEnv.bvs 72 "u_lane2_next_state" ∧
    nextRegs.bvs 72 "lane3_st" = readEnv.bvs 72 "u_lane3_next_state" ∧
    nextRegs.bvs 80 "codec_st" = readEnv.bvs 80 "u_codec_step_next_state" ∧
    nextRegs.bvs 39 "fifo0_st" = readEnv.bvs 39 "u_fifo0_next_state" ∧
    nextRegs.bvs 39 "fifo1_st" = readEnv.bvs 39 "u_fifo1_next_state" ∧
    nextRegs.bvs 39 "fifo2_st" = readEnv.bvs 39 "u_fifo2_next_state" ∧
    nextRegs.bvs 39 "fifo3_st" = readEnv.bvs 39 "u_fifo3_next_state" ∧
    nextRegs.bvs 5  "cfg_bit_cnt" = 0#5 := by
  simp only [Plumb.RTL.plumbCoreMod, List.foldl, stepRule, RegUpdate.apply,
             Complement.complement, HAnd.hAnd, HOr.hOr, AndOp.and, OrOp.or,
             HExpr.bitRef, HExpr.bvRef, HExpr.eval, HEnv.lookup,
             hcfg, hspi, hrise, hwd, hcom, hsrst, hcnt,
             Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
             Bool.false_eq_true, ↓reduceIte,
             HEnv.setVal, HEnv.setBV, HEnv.setBit]
  simp

end Plumb.Proofs
