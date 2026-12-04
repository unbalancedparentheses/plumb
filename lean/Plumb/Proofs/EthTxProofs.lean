import Std.Tactic.BVDecide
import LambdaHDL
import Plumb.Spec.EthTx
import Plumb.Spec.SystemEth
import Plumb.RTL.EthTx

/-!
# 10BASE-T serializer: RTL = spec, and 10 Mbit/s bit timing (`Plumb.Proofs.EthTxProofs`) — SPIKE

1. `ethTxStepExpr_eq_spec`: the LambdaHDL next-state expression emitted as `PlumbEthTxStep` equals
   `stepEthTxBits` for every state and input (same shape as `codecStepExpr_eq_spec`).
2. `ethTxLineExpr_eq_spec`, `ethTxActiveExpr_eq_spec`: the pin-side decode.
3. `ethTx_bit_10M`: at 10 Mbit/s settings (`h1 = 3`, `h2 = 2`), from the start of any bit of the
   preamble, data or FCS, whatever the lanes push, the next five cycles put `~b, ~b, ~b, b, b` on
   TX+ (`b` = the bit) and the serializer is at the start of the next bit (or in TP_IDL).
-/

namespace Plumb.Proofs.EthTx

open LambdaHDL
open Plumb.Spec
open Plumb.RTL

set_option maxHeartbeats 2000000 in
theorem unpack_pack (e : EthTxState) : unpackEthTx (packEthTx e) = e := by
  cases e
  simp only [unpackEthTx, packEthTx, EthTxState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

set_option maxHeartbeats 2000000 in
theorem pack_unpack (v : BitVec 83) : packEthTx (unpackEthTx v) = v := by
  unfold packEthTx unpackEthTx; bv_decide

section
variable {w : Nat}
theorem hx_band (a b : HExpr .bit) : (a &&& b) = .bAnd a b := rfl
theorem hx_bor (a b : HExpr .bit) : (a ||| b) = .bOr a b := rfl
theorem hx_bnot (a : HExpr .bit) : (~~~a) = .bNot a := rfl
theorem hx_vand (a b : HExpr (.bv w)) : (a &&& b) = .bvAnd a b := rfl
theorem hx_vxor (a b : HExpr (.bv w)) : (a ^^^ b) = .bvXor a b := rfl
theorem hx_vnot (a : HExpr (.bv w)) : (~~~a) = .bvNot a := rfl
theorem hx_add (a b : HExpr (.bv w)) : (a + b) = .bvAdd a b := rfl
theorem hx_sub (a b : HExpr (.bv w)) : (a - b) = .bvSub a b := rfl
end

/-- The RTL step on constant inputs (a plain function of bit-vectors). -/
def rtlStep (s : BitVec 83) (r cw : Bool) (cd : BitVec 18) (sr : Bool) (le vl : BitVec 4)
    (a0 a1 a2 a3 : BitVec 8) : BitVec 83 :=
  (ethTxStepExpr (.litBV s) (.litBit r) (.litBit cw) (.litBV cd) (.litBit sr) (.litBV le) (.litBV vl)
    (.litBV a0) (.litBV a1) (.litBV a2) (.litBV a3)).eval HEnv.empty

set_option maxHeartbeats 4000000 in
theorem rtlStep_eq_spec (s : BitVec 83) (r cw : Bool) (cd : BitVec 18) (sr : Bool) (le vl : BitVec 4)
    (a0 a1 a2 a3 : BitVec 8) :
    rtlStep s r cw cd sr le vl a0 a1 a2 a3 = stepEthTxBits s r cw cd sr le vl a0 a1 a2 a3 := by
  simp only [rtlStep, ethTxStepExpr, crc32StepExpr, HExpr.priorityMux, List.foldr, HExpr.eval,
    hx_band, hx_bor, hx_bnot, hx_vand, hx_vxor, hx_vnot, hx_add, hx_sub,
    stepEthTxBits, stepEthTx, packEthTx, unpackEthTx, ethTxPush, crcStep32,
    EthTx.en, EthTx.fcsEn, EthTx.srcMask, EthTx.h1, EthTx.h2, bne]
  dsimp only [HType.denote] at *
  bv_decide

/-- The expression's value depends only on its inputs' values. -/
theorem ethTxStepExpr_eval_lit (env : HEnv) (st : HExpr (.bv 83)) (run cfgWr : HExpr .bit)
    (cfgData : HExpr (.bv 18)) (softRst : HExpr .bit) (laneEn vld : HExpr (.bv 4))
    (d0 d1 d2 d3 : HExpr (.bv 8)) :
    (ethTxStepExpr st run cfgWr cfgData softRst laneEn vld d0 d1 d2 d3).eval env =
      rtlStep (st.eval env) (run.eval env) (cfgWr.eval env) (cfgData.eval env)
        (softRst.eval env) (laneEn.eval env) (vld.eval env) (d0.eval env) (d1.eval env)
        (d2.eval env) (d3.eval env) := by
  rfl

/-- **RTL = spec.** The next-state expression emitted as `PlumbEthTxStep` is `stepEthTxBits`. -/
theorem ethTxStepExpr_eq_spec (env : HEnv) (st : HExpr (.bv 83)) (run cfgWr : HExpr .bit)
    (cfgData : HExpr (.bv 18)) (softRst : HExpr .bit) (laneEn vld : HExpr (.bv 4))
    (d0 d1 d2 d3 : HExpr (.bv 8)) :
    (ethTxStepExpr st run cfgWr cfgData softRst laneEn vld d0 d1 d2 d3).eval env =
      stepEthTxBits (st.eval env) (run.eval env) (cfgWr.eval env) (cfgData.eval env)
        (softRst.eval env) (laneEn.eval env) (vld.eval env) (d0.eval env) (d1.eval env)
        (d2.eval env) (d3.eval env) := by
  rw [ethTxStepExpr_eval_lit, rtlStep_eq_spec]

/-- **Submodule form** (the shape `ChipRefinement` composes: cf. `fifo_child_next`): one
    `stepModule` call of `PlumbEthTxStep` returns `stepEthTxBits` of the child's inputs. -/
theorem eth_child (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbEthTxStepMod cst cin).2.bvs 83 "next_state" =
      stepEthTxBits (cin.bvs 83 "state_in") (cin.bits "run") (cin.bits "cfg_wr")
        (cin.bvs 18 "cfg_data") (cin.bits "soft_rst") (cin.bvs 4 "lane_en") (cin.bvs 4 "vld")
        (cin.bvs 8 "d0") (cin.bvs 8 "d1") (cin.bvs 8 "d2") (cin.bvs 8 "d3") := by
  cases f <;>
  simp [stepModule, plumbEthTxStepMod, ethTxStepExpr_eq_spec, HEnv.setVal, HEnv.setBV, HEnv.setBit,
    HEnv.lookup, HExpr.eval]

theorem ethTxLineExpr_eq_spec (env : HEnv) (st : HExpr (.bv 83)) :
    (ethTxLineExpr st).eval env = ethTxLine (unpackEthTx (st.eval env)) := by
  simp only [ethTxLineExpr, HExpr.eval, hx_vnot, ethTxLine, unpackEthTx]

theorem ethTxActiveExpr_eq_spec (env : HEnv) (st : HExpr (.bv 83)) :
    (ethTxActiveExpr st).eval env = ethTxActive (unpackEthTx (st.eval env)) := by
  simp only [ethTxActiveExpr, HExpr.eval, hx_band, hx_bnot, ethTxActive, EthTx.en, unpackEthTx, bne]
  dsimp only [HType.denote] at *
  bv_decide

/-! ## Bit timing at 10 Mbit/s -/

/-- One run-mode cycle with lane pushes and no SPI command. -/
abbrev runStep (x : BitVec 83) (le vl : BitVec 4) (a b c d : BitVec 8) : BitVec 83 :=
  stepEthTxBits x true false 0#18 false le vl a b c d

/-- TX+ of a packed state. -/
abbrev lineOf (x : BitVec 83) : BitVec 1 := ethTxLine (unpackEthTx x)

set_option maxHeartbeats 8000000 in
/-- **One Manchester bit at 10 Mbit/s.** Enabled, `h1 = 3`, `h2 = 2` (50 MHz), at the start of a
    bit of the preamble, data or FCS (`phase ∈ {1,2,3}`, first half, `cnt = h1 - 1`): whatever the
    lanes push during the five cycles, TX+ is `~b` for three cycles and `b` for two (`b` = the bit
    in `sh[0]`; the mid-bit edge is 60 ns after the bit start), the serializer stays enabled with the
    same configuration, and after the five cycles it is again at the start of a bit (or in TP_IDL,
    whose first half-bit has the same `cnt`). So every bit lasts exactly 100 ns. -/
theorem ethTx_bit_10M (s : BitVec 83)
    (hen : BitVec.extractLsb' 0 1 s = 1#1)
    (hh1 : BitVec.extractLsb' 8 5 s = 3#5) (hh2 : BitVec.extractLsb' 13 5 s = 2#5)
    (hph : BitVec.extractLsb' 18 3 s = 1#3 ∨ BitVec.extractLsb' 18 3 s = 2#3 ∨ BitVec.extractLsb' 18 3 s = 3#3)
    (hhalf : BitVec.extractLsb' 44 1 s = 0#1) (hcnt : BitVec.extractLsb' 45 5 s = 2#5)
    (le0 le1 le2 le3 le4 vl0 vl1 vl2 vl3 vl4 : BitVec 4)
    (a0 b0 c0 d0 a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 a4 b4 c4 d4 : BitVec 8) :
    let s1 := runStep s  le0 vl0 a0 b0 c0 d0
    let s2 := runStep s1 le1 vl1 a1 b1 c1 d1
    let s3 := runStep s2 le2 vl2 a2 b2 c2 d2
    let s4 := runStep s3 le3 vl3 a3 b3 c3 d3
    let s5 := runStep s4 le4 vl4 a4 b4 c4 d4
    let b := BitVec.extractLsb' 30 1 s
    lineOf s = ~~~b ∧ lineOf s1 = ~~~b ∧ lineOf s2 = ~~~b ∧ lineOf s3 = b ∧ lineOf s4 = b ∧
    BitVec.extractLsb' 0 18 s5 = BitVec.extractLsb' 0 18 s ∧
    BitVec.extractLsb' 44 1 s5 = 0#1 ∧ BitVec.extractLsb' 45 5 s5 = 2#5 ∧
    BitVec.extractLsb' 18 3 s5 ≠ 0#3 := by
  simp only [runStep, lineOf, stepEthTxBits, stepEthTx, packEthTx, unpackEthTx, ethTxPush,
    crcStep32, ethTxLine, EthTx.en, EthTx.fcsEn, EthTx.srcMask, EthTx.h1, EthTx.h2, bne]
  simp only [← cond_eq_ite]
  bv_decide

end Plumb.Proofs.EthTx
