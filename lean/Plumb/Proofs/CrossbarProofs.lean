import Std.Tactic.BVDecide
import LambdaHDL
import Plumb.Spec.Crossbar
import Plumb.RTL.Crossbar
import Plumb.Proofs.BitLemmas

/-!
# Machine-Checked LambdaHDL Proofs for Pin & Event Crossbars (`Plumb.Proofs.CrossbarProofs`)

Zero `sorry`s, pure Lean kernel axioms only. Proves:
1. Bit-exact equivalence between `LambdaHDL` `route16Expr` / `eventXbarExpr` (and their
   optimized ASTs via `LambdaHDL.Proofs.eval_opt`) and `Plumb.Spec.Crossbar`.
2. Reset identity routing (`route16 src identitySel64 = src`).
3. Crossbar channel isolation & `setSel64` reprogramming readback.
-/

namespace Plumb.Proofs

open LambdaHDL
open Plumb.Spec
open Plumb.RTL

private theorem mux16_bv_eq (bits : BitVec 16) (sel : BitVec 4) :
    (if (sel == 0x0#4) = true then BitVec.extractLsb' 0 1 bits
     else if (sel == 0x1#4) = true then BitVec.extractLsb' 1 1 bits
     else if (sel == 0x2#4) = true then BitVec.extractLsb' 2 1 bits
     else if (sel == 0x3#4) = true then BitVec.extractLsb' 3 1 bits
     else if (sel == 0x4#4) = true then BitVec.extractLsb' 4 1 bits
     else if (sel == 0x5#4) = true then BitVec.extractLsb' 5 1 bits
     else if (sel == 0x6#4) = true then BitVec.extractLsb' 6 1 bits
     else if (sel == 0x7#4) = true then BitVec.extractLsb' 7 1 bits
     else if (sel == 0x8#4) = true then BitVec.extractLsb' 8 1 bits
     else if (sel == 0x9#4) = true then BitVec.extractLsb' 9 1 bits
     else if (sel == 0xA#4) = true then BitVec.extractLsb' 10 1 bits
     else if (sel == 0xB#4) = true then BitVec.extractLsb' 11 1 bits
     else if (sel == 0xC#4) = true then BitVec.extractLsb' 12 1 bits
     else if (sel == 0xD#4) = true then BitVec.extractLsb' 13 1 bits
     else if (sel == 0xE#4) = true then BitVec.extractLsb' 14 1 bits
     else BitVec.extractLsb' 15 1 bits) = mux16 bits sel := by
  unfold mux16
  rcases BitLemmas.bv4_cases sel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, BitVec.reduceToNat]; plumb_bv_bits)

/-- The reference comparison chain evaluates to `Plumb.Spec.mux16`. -/
theorem mux16ExprChain_eq_spec (env : HEnv) (bits : HExpr (.bv 16)) (sel : HExpr (.bv 4)) :
    (mux16ExprChain bits sel).eval env = mux16 (bits.eval env) (sel.eval env) := by
  dsimp only [mux16ExprChain, HExpr.priorityMux, List.foldr, HExpr.eval]
  exact mux16_bv_eq (bits.eval env) (sel.eval env)

/-- The balanced-tree `mux16Expr` (emitted into `PlumbPinXbar`) computes exactly what the original
    comparison chain `mux16ExprChain` computes, in every environment. -/
theorem mux16Expr_eq_chain (env : HEnv) (bits : HExpr (.bv 16)) (sel : HExpr (.bv 4)) :
    (mux16Expr bits sel).eval env = (mux16ExprChain bits sel).eval env := by
  simp only [mux16Expr, mux16ExprChain, HExpr.eval_indexedMux, HExpr.priorityMux, List.foldr,
    HExpr.eval]
  generalize sel.eval env = s
  rcases BitLemmas.bv4_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `LambdaHDL` `mux16Expr` evaluates identically to `Plumb.Spec.mux16` for ALL environments. -/
theorem mux16Expr_eq_spec (env : HEnv) (bits : HExpr (.bv 16)) (sel : HExpr (.bv 4)) :
    (mux16Expr bits sel).eval env = mux16 (bits.eval env) (sel.eval env) := by
  rw [mux16Expr_eq_chain]
  exact mux16ExprChain_eq_spec env bits sel

private theorem cat16_assoc (b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 1) :
    b15 ++ (b14 ++ (b13 ++ (b12 ++ (b11 ++ (b10 ++ (b9 ++ (b8 ++
    (b7 ++ (b6 ++ (b5 ++ (b4 ++ (b3 ++ (b2 ++ (b1 ++ b0)))))))))))))) =
    b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 ++
    b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 := by
  plumb_bv_bits

/-- `LambdaHDL` `route16Expr` (and its optimized IR emitted to `PlumbPinXbar`) matches
    `Plumb.Spec.route16` for ALL 16-bit inputs and ALL 64-bit routing tables! -/
theorem route16Expr_eq_spec (env : HEnv) (src : HExpr (.bv 16)) (sel64 : HExpr (.bv 64)) :
    (route16Expr src sel64).opt.eval env = route16 (src.eval env) (sel64.eval env) := by
  rw [LambdaHDL.Proofs.eval_opt]
  dsimp only [route16Expr, route16, HExpr.eval]
  simp only [mux16Expr_eq_spec, HExpr.eval]
  apply cat16_assoc

/-- Default reset crossbar (`identitySel64`) is the exact identity permutation on all 16 pins. -/
theorem route16_identity (src : BitVec 16) :
    route16 src identitySel64 = src := by
  unfold route16 identitySel64 mux16
  plumb_bv_bits

/-- Crossbar channel isolation: mutating any source bit other than `sel` leaves `mux16` unchanged. -/
theorem mux16_isolation (bits1 bits2 : BitVec 16) (sel : BitVec 4)
    (h : BitVec.extractLsb' 0 1 (bits1 >>> sel.toNat) = BitVec.extractLsb' 0 1 (bits2 >>> sel.toNat)) :
    mux16 bits1 sel = mux16 bits2 sel := by
  exact h

/-- Reprogramming one channel `idx` via `setSel64` sets that channel's 4-bit selector cleanly. -/
theorem setSel64_readback (sel64 : BitVec 64) (idx val : BitVec 4) :
    BitVec.extractLsb' 0 4 ((setSel64 sel64 idx val) >>> (idx.toNat * 4)) = val := by
  unfold setSel64
  have h : idx = 0x0#4 ∨ idx = 0x1#4 ∨ idx = 0x2#4 ∨ idx = 0x3#4 ∨
           idx = 0x4#4 ∨ idx = 0x5#4 ∨ idx = 0x6#4 ∨ idx = 0x7#4 ∨
           idx = 0x8#4 ∨ idx = 0x9#4 ∨ idx = 0xA#4 ∨ idx = 0xB#4 ∨
           idx = 0xC#4 ∨ idx = 0xD#4 ∨ idx = 0xE#4 ∨ idx = 0xF#4 := BitLemmas.bv4_cases idx
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> plumb_bv_bits_all

/-- `LambdaHDL` `eventXbarExpr` (and its optimized IR emitted to `PlumbEventXbar`)
    matches `Plumb.Spec.eventXbar` for ALL environments! -/
theorem eventXbarExpr_eq_spec (env : HEnv) (e0 e1 e2 e3 : HExpr (.bv 4)) :
    (eventXbarExpr e0 e1 e2 e3).opt.eval env =
      eventXbar (e0.eval env) (e1.eval env) (e2.eval env) (e3.eval env) := by
  rw [LambdaHDL.Proofs.eval_opt]
  rfl

/-- Any lane asserting an event mask guarantees that mask appears on the global event bus. -/
theorem eventXbar_preserves_pulse (e0 e1 e2 e3 mask : BitVec 4)
    (h : (e0 &&& mask) = mask) :
    (eventXbar e0 e1 e2 e3 &&& mask) = mask := by
  unfold eventXbar
  plumb_bv_bits_all

end Plumb.Proofs
