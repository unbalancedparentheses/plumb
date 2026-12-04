import LambdaHDL
import Plumb.Spec.Verifier
import Plumb.RTL.Verifier
import Plumb.Proofs.BitLemmas
import Plumb.Proofs.MuxLemmas

/-!
# The checker circuit computes the checker function (`Plumb.Proofs.VerifierProofs`)

`PlumbVerifier`'s three outputs equal the spec functions of `Plumb.Spec.Verifier` on every input:
`ckStepExpr_eval` (`ckStepBits`), `ckAllowExpr_eval` (`ckAllowBits`), `ckStatusExpr_eval`
(`ckStatusBits`). Kernel-checked: `plumb_bv_bits_all` and `simp`, no `bv_decide`.
-/

namespace Plumb.Proofs

open LambdaHDL
open Plumb.Spec
open Plumb.RTL

theorem unpackCk_packCk (c : CkState) : unpackCk (packCk c) = c := by
  cases c
  simp only [unpackCk, packCk, CkState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> plumb_bv_bits_all

theorem packCk_unpackCk (v : BitVec 21) : packCk (unpackCk v) = v := by
  unfold packCk unpackCk
  plumb_bv_bits_all

theorem packCk_default : packCk {} = 0#21 := by decide

theorem unpackCk_zero : unpackCk 0#21 = {} := by decide

macro "ck_eval_simp" : tactic => `(tactic|
  simp only [HExpr.eval, HExpr.bitRef, HExpr.bvRef, Complement.complement, HAnd.hAnd, HOr.hOr,
    AndOp.and, OrOp.or, HAdd.hAdd, HSub.hSub, Add.add, Sub.sub, eval_mux4_chain])

theorem ckVerifiedExpr_eval (env : HEnv) (st : HExpr (.bv 21)) :
    (ckVerifiedExpr st).eval env = ckVerified (unpackCk (st.eval env)) := by
  simp only [ckVerifiedExpr]
  ck_eval_simp
  rfl

theorem ckAllowExpr_eval (env : HEnv) (st : HExpr (.bv 21)) (pc : HExpr (.bv 6)) (b : HExpr .bit) :
    (ckAllowExpr st pc b).eval env = ckAllowBits (st.eval env) (pc.eval env) (b.eval env) := by
  simp only [ckAllowExpr]
  ck_eval_simp
  rw [ckVerifiedExpr_eval]
  rfl

theorem ckStatusExpr_eval (env : HEnv) (st : HExpr (.bv 21)) (b : HExpr .bit) :
    (ckStatusExpr st b).eval env = ckStatusBits (st.eval env) (b.eval env) := by
  simp only [ckStatusExpr]
  ck_eval_simp
  rw [ckVerifiedExpr_eval]
  simp only [ckStatusBits, ckStatus, ckReportAddr, unpackCk]
  rfl

theorem wordLegalExpr_eval (env : HEnv) (w : HExpr (.bv 16)) :
    (wordLegalExpr w).eval env = wordLegal (w.eval env) := by
  simp only [wordLegalExpr]; ck_eval_simp; rfl

theorem isJumpExpr_eval (env : HEnv) (w : HExpr (.bv 16)) :
    (isJumpExpr w).eval env = isJump (w.eval env) := by
  simp only [isJumpExpr]; ck_eval_simp; rfl

theorem isJmpAlwaysExpr_eval (env : HEnv) (w : HExpr (.bv 16)) :
    (isJmpAlwaysExpr w).eval env = isJmpAlways (w.eval env) := by
  simp only [isJmpAlwaysExpr]; ck_eval_simp; rfl

theorem ckStepExpr_eval (env : HEnv) (st : HExpr (.bv 21)) (a : HExpr (.bv 6)) (w : HExpr (.bv 16)) :
    (ckStepExpr st a w).eval env = ckStepBits (st.eval env) (a.eval env) (w.eval env) := by
  simp only [ckStepExpr]
  ck_eval_simp
  simp only [wordLegalExpr_eval, isJumpExpr_eval, isJmpAlwaysExpr_eval]
  generalize st.eval env = v
  generalize a.eval env = a
  generalize w.eval env = w
  have hb : (if (a == 0#6) = true then ({} : CkState) else unpackCk v) =
      unpackCk (if (a == 0#6) = true then 0#21 else v) := by
    split <;> simp [unpackCk_zero]
  simp only [ckStepBits, ckStep, hb, jumpTarget]
  generalize (if (a == 0#6) = true then 0#21 else v) = u
  simp only [unpackCk]
  generalize wordLegal w = L
  generalize isJump w = J
  generalize isJmpAlways w = JA
  generalize (0#1 ++ a == BitVec.extractLsb' 0 7 u) = O
  generalize (BitVec.extractLsb' 14 6 u).ult (BitVec.extractLsb' 0 6 w) = U
  by_cases he : (BitVec.extractLsb' 7 1 u == 1#1) = true
  · simp only [he, ↓reduceIte]
    exact packCk_unpackCk u |>.symm
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    cases L <;> cases J <;> cases JA <;> cases O <;> cases U <;>
      simp only [packCk, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] <;> plumb_bv_bits_all

/-! ### Folding the checker over a word list -/

theorem ckFeed_append (st : CkState) (a : Nat) (l r : List (BitVec 16)) :
    ckFeed st a (l ++ r) = ckFeed (ckFeed st a l) (a + l.length) r := by
  induction l generalizing st a with
  | nil => simp [ckFeed]
  | cons w l ih =>
    simp only [List.cons_append, ckFeed, ih, List.length_cons]
    rw [show a + 1 + l.length = a + (l.length + 1) by omega]

theorem ckFeed_snoc (st : CkState) (a : Nat) (l : List (BitVec 16)) (w : BitVec 16) :
    ckFeed st a (l ++ [w]) = ckStep (ckFeed st a l) (BitVec.ofNat 6 (a + l.length)) w := by
  rw [ckFeed_append]; rfl

/-- `x &&& ~~~m` is idempotent in `m`. -/
theorem and_not_idem (x m : BitVec 4) : (x &&& ~~~m) &&& ~~~m = x &&& ~~~m := by
  rw [BitVec.and_assoc, BitVec.and_self]

/-- Bit 0 of `mask &&& allowMask`: when lane 0 is allowed and the other lanes are masked off. -/
theorem one_and_allow (b3 b2 b1 : Bool) :
    1#4 &&& ((if b3 then 1#1 else 0#1) ++ ((if b2 then 1#1 else 0#1) ++
      ((if b1 then 1#1 else 0#1) ++ (if true then 1#1 else 0#1)))) = 1#4 := by
  cases b3 <;> cases b2 <;> cases b1 <;> decide

end Plumb.Proofs
