import LambdaHDL

/-!
# `mux4` as a comparison chain (`Plumb.Proofs.MuxLemmas`)

LambdaHDL builds `HExpr.mux4` as a balanced tree of binary muxes (`HExpr.indexedMux`). The
refinement proofs reason about it as the first-match comparison chain it used to be; this lemma
says the two evaluate identically, so the proofs can rewrite one into the other. Kernel-checked.
-/

namespace Plumb.Proofs

open LambdaHDL HExpr

/-- The 4-way tree mux evaluates like the chain `sel = 0 ? x0 : sel = 1 ? x1 : sel = 2 ? x2 : x3`. -/
theorem eval_mux4_chain {t : HType} (env : HEnv) (sel : HExpr (.bv 2)) (x0 x1 x2 x3 : HExpr t) :
    (HExpr.mux4 sel x0 x1 x2 x3).eval env =
      (HExpr.mux (sel === .litBV (0#2)) x0
        (.mux (sel === .litBV (1#2)) x1
          (.mux (sel === .litBV (2#2)) x2 x3))).eval env := by
  simp only [HExpr.mux4, eval_indexedMux, HExpr.eval]
  have h : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by decide
  rcases h (sel.eval env) with h | h | h | h <;> simp only [h] <;> rfl

end Plumb.Proofs
