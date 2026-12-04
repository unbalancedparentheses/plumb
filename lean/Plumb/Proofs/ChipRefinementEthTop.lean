import Plumb.Proofs.ChipRefinementEth

/-!
# Whole-chip refinement with the 10BASE-T serializer (`Plumb.Proofs.ChipRefinementEthTop`) — SPIKE

`ChipRefinementEth` re-runs `ChipRefinement` on `plumbDesignEth` (the chip part is unchanged:
`chip_refines` there holds verbatim for the extended RTL). This file adds the serializer register,
its next state, and the overridden outputs, and composes them into `chip_refines_eth`.
-/

namespace Plumb.Proofs.ChipEth

open LambdaHDL
open Plumb.Spec
open Plumb.RTL

section Top
variable {s : ChipState} {m : ModState} (hR : Rel s m) (ui uio : BitVec 8)
include hR

theorem R_out {e : EthTxState} (hE : m.regs.bvs 83 "eth_st" = packEthTx e) :
    (RR m ui uio).bvs 16 "u_out_xbar_out" =
    route16 (ethOverride16 e (s.lane3.outPin ++ s.lane2.outPin ++ s.lane1.outPin ++ s.lane0.outPin)
      (~~~(ethTxLine e) ++ ethTxLine e)) s.outSel64 := by
  layers_simp
  spec_simp hR
  rw [hE, Plumb.Proofs.EthTx.unpack_pack, app4]
theorem R_oe {e : EthTxState} (hE : m.regs.bvs 83 "eth_st" = packEthTx e) :
    (RR m ui uio).bvs 16 "u_oe_xbar_out" =
    route16 (ethOverride16 e (s.lane3.outOe ++ s.lane2.outOe ++ s.lane1.outOe ++ s.lane0.outOe) 3#2)
      s.outSel64 := by
  layers_simp
  spec_simp hR
  rw [hE, Plumb.Proofs.EthTx.unpack_pack, app4]
omit hR in
theorem lane_hostTxVld (l : LaneState) : BitVec.extractLsb' 71 1 (packLane l) = l.hostTxVld := by
  cases l; unfold packLane; bv_decide
theorem R_eth_next {e : EthTxState} (hE : m.regs.bvs 83 "eth_st" = packEthTx e) :
    (RR m ui uio).bvs 83 "u_eth_next_state" = packEthTx (stepChipEth ⟨s, e⟩ true ui uio).eth := by
  layers_simp
  spec_simp hR
  rw [hE]
  simp only [lane_hostTx, lane_hostTxVld, stepChipEth, stepEthTxBits, Plumb.Proofs.EthTx.unpack_pack,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

end Top

/-- `PlumbCore`'s output assigner with the serializer override (cf. `plumbCore_outputs_eq_spec`). -/
theorem outputs_eq_eth (st : ChipStateEth) (cfgMode : Bool) (readEnv : HEnv)
    (hcfg : readEnv.bits "cfg_mode" = cfgMode)
    (hrb  : readEnv.bvs 2 "rb_lane" = st.chip.rbLane)
    (hl0  : readEnv.bvs 72 "lane0_st" = packLane st.chip.lane0)
    (hl1  : readEnv.bvs 72 "lane1_st" = packLane st.chip.lane1)
    (hl2  : readEnv.bvs 72 "lane2_st" = packLane st.chip.lane2)
    (hl3  : readEnv.bvs 72 "lane3_st" = packLane st.chip.lane3)
    (hout : readEnv.bvs 16 "u_out_xbar_out" =
      route16 (ethOverride16 st.eth (st.chip.lane3.outPin ++ st.chip.lane2.outPin ++ st.chip.lane1.outPin ++
        st.chip.lane0.outPin) (~~~(ethTxLine st.eth) ++ ethTxLine st.eth)) st.chip.outSel64)
    (hoe  : readEnv.bvs 16 "u_oe_xbar_out" =
      route16 (ethOverride16 st.eth (st.chip.lane3.outOe ++ st.chip.lane2.outOe ++ st.chip.lane1.outOe ++
        st.chip.lane0.outOe) 3#2) st.chip.outSel64) :
    let outEnv := plumbCoreEthMod.outputs.foldl
      (fun (env : HEnv) (o : OutAssign) => env.setVal (t := o.ty) o.name (o.expr.eval readEnv))
      HEnv.empty
    outEnv.bvs 8 "uo_out"  = (chipOutputsEth st cfgMode).uoOut ∧
    outEnv.bvs 8 "uio_out" = (chipOutputsEth st cfgMode).uioOut ∧
    outEnv.bvs 8 "uio_oe"  = (chipOutputsEth st cfgMode).uioOe := by
  have hex : ∀ (l : LaneState), BitVec.extractLsb' 63 8 (packLane l) = l.hostTx := by
    intro l; cases l; unfold packLane; bv_decide
  simp only [plumbCoreEthMod, plumbCoreMod, List.foldl, HEnv.setVal, HEnv.setBV,
             HExpr.mux4, HExpr.bitRef, HExpr.bvRef, HExpr.eval, HEnv.lookup,
             hcfg, hrb, hl0, hl1, hl2, hl3, hout, hoe, hex, route16Fast_eq, chipOutputsEth]
  simp

/-- RTL state `m` holds the extended spec state: the chip part as in `Rel`, plus the serializer. -/
structure RelEth (S : ChipStateEth) (m : ModState) : Prop where
  chip : Rel S.chip m
  eth  : m.regs.bvs 83 "eth_st" = packEthTx S.eth

/-- **One-cycle refinement (state), with the serializer.** -/
theorem chip_step_rel_eth {S : ChipStateEth} {m : ModState} (hR : RelEth S m) (ui uio : BitVec 8) :
    RelEth (stepChipEth S true ui uio) (stepDesign plumbDesignEth m (inEnvOf ui uio)).1 := by
  obtain ⟨s, e⟩ := S
  refine ⟨?_, ?_⟩
  · rw [stepChipEth_chip]; exact chip_step_rel hR.chip ui uio
  · rw [step_regs, N_eth, R_eth_next hR.chip ui uio hR.eth]

/-- **One-cycle refinement (outputs), with the serializer.** -/
theorem chip_step_outputs_eth {S : ChipStateEth} {m : ModState} (hR : RelEth S m) (ui uio : BitVec 8) :
    (stepDesign plumbDesignEth m (inEnvOf ui uio)).2.bvs 8 "uo_out" = (chipOutputsEth S (Sig.cfgMode ui)).uoOut ∧
    (stepDesign plumbDesignEth m (inEnvOf ui uio)).2.bvs 8 "uio_out" = (chipOutputsEth S (Sig.cfgMode ui)).uioOut ∧
    (stepDesign plumbDesignEth m (inEnvOf ui uio)).2.bvs 8 "uio_oe" = (chipOutputsEth S (Sig.cfgMode ui)).uioOe := by
  obtain ⟨s, e⟩ := S
  have hC := hR.chip
  rw [stepDesign_eq, stepModule_out]
  exact outputs_eq_eth ⟨s, e⟩ (Sig.cfgMode ui) (RR m ui uio) (R_cfg_mode ui uio)
    (R_rb_lane hC ui uio) (R_lane0_st hC ui uio) (R_lane1_st hC ui uio) (R_lane2_st hC ui uio)
    (R_lane3_st hC ui uio) (R_out hC ui uio hR.eth) (R_oe hC ui uio hR.eth)

theorem init_rel_eth : RelEth {} (initDesignState plumbDesignEth) where
  chip := init_rel
  eth := by init_simp

/-- The extended spec chip after a stream of cycles with `rst_n = 1`. -/
noncomputable def specRunEth (s : ChipStateEth) : List (BitVec 8 × BitVec 8) → ChipStateEth
  | [] => s
  | (ui, uio) :: rest => specRunEth (stepChipEth s true ui uio) rest

set_option maxHeartbeats 2000000 in
theorem run_rel_eth {s : ChipStateEth} {m : ModState} (hR : RelEth s m) (ins : List (BitVec 8 × BitVec 8)) :
    RelEth (specRunEth s ins) (rtlRun m ins) := by
  induction ins generalizing s m with
  | nil => exact hR
  | cons x rest ih =>
    obtain ⟨ui, uio⟩ := x
    exact ih (chip_step_rel_eth hR ui uio)

/-- **Whole-chip refinement with the 10BASE-T serializer (state).** -/
theorem chip_refines_eth (ins : List (BitVec 8 × BitVec 8)) :
    RelEth (specRunEth {} ins) (rtlRun (initDesignState plumbDesignEth) ins) :=
  run_rel_eth init_rel_eth ins

/-- **Whole-chip refinement with the 10BASE-T serializer (outputs).** -/
theorem chip_outputs_refine_eth (ins : List (BitVec 8 × BitVec 8)) (ui uio : BitVec 8) :
    let o := (stepDesign plumbDesignEth (rtlRun (initDesignState plumbDesignEth) ins) (inEnvOf ui uio)).2
    let c := chipOutputsEth (specRunEth {} ins) (BitVec.extractLsb' 7 1 ui == 1#1)
    o.bvs 8 "uo_out" = c.uoOut ∧ o.bvs 8 "uio_out" = c.uioOut ∧ o.bvs 8 "uio_oe" = c.uioOe :=
  chip_step_outputs_eth (chip_refines_eth ins) ui uio
end Plumb.Proofs.ChipEth
