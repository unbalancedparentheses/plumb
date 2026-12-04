import LambdaHDL
import Plumb.Spec.EthTx
import Plumb.RTL.EthTx
import Plumb.Spec.SystemEth
import Plumb.Proofs.BitLemmas

/-!
# 10BASE-T serializer: RTL = spec (`Plumb.Proofs.EthTxProofs`)

Kernel-checked (no `bv_decide`): every `PlumbEthTxStep` expression evaluates to its spec function
by unfolding `HExpr.eval`, because the RTL and the spec are written in the same shape. These are
the facts `ChipRefinement` uses for the `u_eth` instance and the overridden output vectors.
-/

namespace Plumb.Proofs.EthTx

open LambdaHDL
open Plumb.Spec
open Plumb.RTL

theorem ethTxActiveExpr_eval (env : HEnv) (st : HExpr (.bv 83)) :
    (ethTxActiveExpr st).eval env = ethTxActive (st.eval env) := rfl

theorem ethTxLineExpr_eval (env : HEnv) (st : HExpr (.bv 83)) :
    (ethTxLineExpr st).eval env = ethTxLine (st.eval env) := rfl

theorem ethTxPairExpr_eval (env : HEnv) (st : HExpr (.bv 83)) :
    (ethTxPairExpr st).eval env = ethTxPair (st.eval env) := rfl

theorem ethOverrideExpr_eval (env : HEnv) (st : HExpr (.bv 83)) (base : HExpr (.bv 16))
    (v : HExpr (.bv 2)) :
    (ethOverrideExpr st base v).eval env = ethOverride (st.eval env) (base.eval env) (v.eval env) := by
  simp only [ethOverrideExpr, ethOverride, ethTxActiveExpr, ethTxActive, HExpr.eval,
    Complement.complement, HAnd.hAnd, AndOp.and]
  rfl

theorem ethTxStepExpr_eval (env : HEnv) (st : HExpr (.bv 83)) (run cfgWr : HExpr .bit)
    (cfgData : HExpr (.bv 18)) (softRst : HExpr .bit) (laneEn vld : HExpr (.bv 4))
    (d0 d1 d2 d3 : HExpr (.bv 8)) :
    (ethTxStepExpr st run cfgWr cfgData softRst laneEn vld d0 d1 d2 d3).eval env =
      ethTxStep (st.eval env) (run.eval env) (cfgWr.eval env) (cfgData.eval env)
        (softRst.eval env) (laneEn.eval env) (vld.eval env) (d0.eval env) (d1.eval env)
        (d2.eval env) (d3.eval env) := by
  simp only [ethTxStepExpr, ethTxStep, ethCrcStepExpr, ethCrcStep, HExpr.eval,
    Complement.complement, HAnd.hAnd, HOr.hOr, AndOp.and, OrOp.or, HXor.hXor, XorOp.xor,
    HAdd.hAdd, HSub.hSub, Add.add, Sub.sub]
  rfl

/-- One `stepModule` call of `PlumbEthTxStep` returns `ethTxStep` of its inputs. -/
theorem eth_child (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbEthTxStepMod cst cin).2.bvs 83 "next_state" =
      ethTxStep (cin.bvs 83 "state_in") (cin.bits "run") (cin.bits "cfg_wr")
        (cin.bvs 18 "cfg_data") (cin.bits "soft_rst") (cin.bvs 4 "lane_en") (cin.bvs 4 "vld")
        (cin.bvs 8 "d0") (cin.bvs 8 "d1") (cin.bvs 8 "d2") (cin.bvs 8 "d3") := by
  cases f <;> rw [stepModule] <;>
  simp [combPortCount, Nat.repeat, plumbEthTxStepMod, ethTxStepExpr_eval, HEnv.setVal, HEnv.setBV, HEnv.setBit,
    HEnv.lookup, HExpr.eval]

/-! ## A disabled serializer stays disabled and idle in run mode -/

/-- A disabled serializer never drives the pins. -/
theorem ethTxActive_of_off (e : BitVec 83) (h : EthTx.en e = false) : ethTxActive e = false := by
  simp only [EthTx.en] at h
  simp only [ethTxActive, h, Bool.false_and]

theorem slice0_cfg (e : BitVec 83) :
    BitVec.extractLsb' 0 1 (BitVec.extractLsb' 0 18 e) = BitVec.extractLsb' 0 1 e := by plumb_bv_bits

theorem slice0_cleared (c : BitVec 18) :
    BitVec.extractLsb' 0 1 (0#65 ++ c) = BitVec.extractLsb' 0 1 c := by plumb_bv_bits

/-- In run mode (no SPI command can commit) a disabled serializer stays disabled. -/
theorem ethTxNext_off (s : ChipState) (e : BitVec 83) (ui : BitVec 8)
    (hrun : (BitVec.extractLsb' 7 1 ui == 1#1) = false) (h : EthTx.en e = false) :
    EthTx.en (ethTxNext s e ui) = false := by
  simp only [EthTx.en] at h ⊢
  simp only [ethTxNext, ethTxStep, hrun, Bool.false_and, Bool.false_eq_true, ↓reduceIte, slice0_cfg, h,
    Bool.not_false, Bool.or_true]
  rw [slice0_cleared, slice0_cfg, h]

/-- With the serializer disabled, the chip-with-serializer's pins are `chipOutputs`. -/
theorem chipOutputsEth_off (S : ChipStateEth) (c : Bool) (h : EthTx.en S.eth = false) :
    chipOutputsEth S c = chipOutputs S.chip c :=
  chipOutputsEth_idle S c (ethTxActive_of_off S.eth h)

end Plumb.Proofs.EthTx
