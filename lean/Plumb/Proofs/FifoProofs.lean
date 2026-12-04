import Std.Tactic.BVDecide
import LambdaHDL
import Plumb.Spec.Fifo
import Plumb.Proofs.MuxLemmas
import Plumb.RTL.Fifo
import Plumb.Proofs.BitLemmas

/-!
# Formal Streaming Host RX FIFO Proofs (`Plumb.Proofs.FifoProofs`)

Zero `sorry`s, pure Lean kernel axioms only. Proves:
1. `rxFifoStepExpr_eq_spec`: Optimized LambdaHDL `rxFifoStepExpr.opt` (emitted to `PlumbRxFifo.sv`)
   equals `Plumb.Spec.stepRxFifoBits` for EVERY 39-bit FIFO state, push/pop control, and data byte!
2. `stepRxFifo_cnt_le_4`: Capacity invariant `f.cnt ≤ 4 → (stepRxFifo f push d pop).cnt ≤ 4` for ALL inputs!
3. `stepRxFifo_fifo_ordering`: Pushing arbitrary bytes `a` then `b` into an empty FIFO and popping twice
   delivers `a` then `b` in exact FIFO order and leaves `valid = 0`!
-/

namespace Plumb.Proofs

open LambdaHDL
open Plumb.Spec
open Plumb.RTL

/-- **Bit-Exact LambdaHDL Refinement Theorem (`rxFifoStepExpr_eq_spec`):**
    The optimized `LambdaHDL` expression emitted into `src/PlumbRxFifo.sv` matches
    `Plumb.Spec.stepRxFifoBits` across ALL 39-bit states, push/pop controls, and bytes! -/
theorem rxFifoStepExpr_eq_spec
    (env : HEnv) (st : BitVec 39) (push : Bool) (pushData : BitVec 8) (pop : Bool) :
    (rxFifoStepExpr (.litBV st) (.litBit push) (.litBV pushData) (.litBit pop)).opt.eval env =
      stepRxFifoBits st push pushData pop := by
  rw [LambdaHDL.Proofs.eval_opt]
  simp only [rxFifoStepExpr, packFifoExpr, eval_mux4_chain,
             Complement.complement, HAnd.hAnd, HOr.hOr, AndOp.and, OrOp.or,
             HAdd.hAdd, HSub.hSub, Add.add, Sub.sub,
             HExpr.eval, stepRxFifoBits, stepRxFifo, unpackRxFifo, packRxFifo,
             rxFifoHead, rxFifoValid, bne]
  rfl

/-- **Universal FIFO Capacity Safety Theorem (`stepRxFifo_cnt_le_4`):**
    Starting from any valid occupancy `f.cnt ≤ 4`, ANY combination of push/pop
    (including simultaneous push+pop when full or pop when empty) strictly preserves `cnt ≤ 4`! -/
theorem stepRxFifo_cnt_le_4
    (f : RxFifoState) (push : Bool) (d : BitVec 8) (pop : Bool)
    (hle : f.cnt ≤ 4#3) :
    (stepRxFifo f push d pop).cnt ≤ 4#3 := by
  rcases f with ⟨b0, b1, b2, b3, rp, wp, cnt⟩
  simp only at hle
  simp only [stepRxFifo]
  by_cases h0 : cnt = 0#3 <;> by_cases h4 : cnt = 4#3 <;> cases push <;> cases pop <;>
    simp [h0, h4] <;> bv_omega

/-- **Universal FIFO Ordering Theorem (`stepRxFifo_fifo_ordering`):**
    Pushing any two bytes `a, b : BitVec 8` into an empty FIFO and popping them
    returns `a` first (`valid = 1`), `b` second (`valid = 1`), then empty (`valid = 0`)! -/
theorem stepRxFifo_fifo_ordering (a b : BitVec 8) :
    let f0 : RxFifoState := {}
    let f1 := stepRxFifo f0 true a false
    let f2 := stepRxFifo f1 true b false
    let f3 := stepRxFifo f2 false 0#8 true
    let f4 := stepRxFifo f3 false 0#8 true
    rxFifoValid f2 = 1#1 ∧ rxFifoHead f2 = a ∧
    rxFifoValid f3 = 1#1 ∧ rxFifoHead f3 = b ∧
    rxFifoValid f4 = 0#1 := by
  dsimp only [stepRxFifo, rxFifoValid, rxFifoHead]
  plumb_bv_bits_all

end Plumb.Proofs
