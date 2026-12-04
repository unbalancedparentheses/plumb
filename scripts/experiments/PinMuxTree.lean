import Plumb.Proofs.CrossbarProofs

/-!
# Balanced pin crossbar experiment

Generate a drop-in `PlumbPinXbar` for a separate synthesis run from the repository root.

```sh
lake env lean --run scripts/experiments/PinMuxTree.lean /tmp/PlumbPinXbar.sv
```

Use the generated file in place of `src/PlumbPinXbar.sv` in the IHP synthesis flow.
The sixteen 4-bit selectors are independent, so duplicate routes and fan-out are supported.
-/

open LambdaHDL HExpr Plumb.RTL

namespace Plumb.Experiments.PinMuxTree

/-- At depth d, select between the two halves of a block of 2^d inputs. -/
def tree {α : Type} (leaf : Nat → α) (choose : Nat → α → α → α) : Nat → Nat → α
  | 0, base => leaf base
  | d + 1, base => choose d (tree leaf choose d (base + 2^d)) (tree leaf choose d base)

def muxTree (bits : HExpr (.bv 16)) (sel : HExpr (.bv 4)) : HExpr (.bv 1) :=
  tree (fun i => .bvSlice bits i 1)
    (fun d hi lo => .mux ((.bvSlice sel d 1) === .litBV 1#1) hi lo) 4 0

def route16Expr (src : HExpr (.bv 16)) (sel64 : HExpr (.bv 64)) : HExpr (.bv 16) :=
  let pin (i : Nat) := muxTree src (.bvSlice sel64 (4 * i) 4)
  pin 15 ++ pin 14 ++ pin 13 ++ pin 12 ++ pin 11 ++ pin 10 ++ pin 9 ++ pin 8 ++
    pin 7 ++ pin 6 ++ pin 5 ++ pin 4 ++ pin 3 ++ pin 2 ++ pin 1 ++ pin 0

theorem muxTree_eq_spec (env : HEnv) (src : HExpr (.bv 16)) (sel : HExpr (.bv 4)) :
    (muxTree src sel).eval env = Plumb.Spec.mux16 (src.eval env) (sel.eval env) := by
  let valTree (x : BitVec 16) (s : BitVec 4) :=
    tree (fun i => x.extractLsb' i 1)
      (fun d hi lo => if s.extractLsb' d 1 == 1#1 then hi else lo)
  have correct (x : BitVec 16) (s : BitVec 4) :
      valTree x s 4 0 = Plumb.Spec.mux16 x s := by
    dsimp [valTree, tree, Plumb.Spec.mux16]
    bv_decide
  exact correct (src.eval env) (sel.eval env)

theorem route16_eq_original (env : HEnv) (src : HExpr (.bv 16)) (sel64 : HExpr (.bv 64)) :
    (route16Expr src sel64).eval env = (Plumb.RTL.route16Expr src sel64).eval env := by
  dsimp only [route16Expr, Plumb.RTL.route16Expr, HExpr.eval]
  simp only [muxTree_eq_spec, Plumb.Proofs.mux16Expr_eq_spec]

def candidate : HModule :=
  { plumbPinXbarMod with
    outputs := [{ name := "out", ty := .bv 16, expr := route16Expr (bvRef 16 "src") (bvRef 64 "sel64") }] }

end Plumb.Experiments.PinMuxTree

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "Supply a SystemVerilog output path")
  IO.FS.writeFile out (LambdaHDL.Backend.Verilog.emitSingleModule Plumb.Experiments.PinMuxTree.candidate)
