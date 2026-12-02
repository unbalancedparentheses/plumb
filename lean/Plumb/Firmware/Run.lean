import Std.Tactic.BVDecide
import Plumb.Spec.ISA
import Plumb.Firmware.Programs

/-!
# Running one lane against arbitrary inputs (`Plumb.Firmware.Run`)

`runF rom inp s n` steps one lane of the ISA model (`stepLane`, enabled) for `n` cycles. On
cycle `k` the lane sees `inp k`: its four input pins, the event bus, the head and valid bit of
its host FIFO, and the codec response. In the chip these come from the input crossbar, the event
crossbar, the lane's `PlumbRxFifo` and the shared codec (`Plumb.Spec.System.stepChip`).

The firmware theorems quantify over `inp`, constraining it only at the cycles where the program
reads it.

`runF` consumes inputs front to back, so unfolding one step at a time keeps the state a flat
structure; `lane_step` does exactly one such step.
-/

namespace Plumb.Firmware

open Plumb.Spec

/-- Everything a lane reads from outside on one cycle. -/
structure LaneIn where
  inPin     : BitVec 4 := 0#4
  evtIn     : BitVec 4 := 0#4
  hostRx    : BitVec 8 := 0#8
  hostRxVld : BitVec 1 := 0#1
  cresp     : CodecResp := {}

/-- One enabled cycle of a lane running `rom`. -/
def stepIn (rom : BitVec 6 → BitVec 16) (s : LaneState) (i : LaneIn) : LaneState :=
  stepLane true s (rom s.pc) i.inPin i.evtIn i.hostRx i.hostRxVld i.cresp

/-- `n` cycles; cycle `k` sees `inp k`. -/
def runF (rom : BitVec 6 → BitVec 16) : (Nat → LaneIn) → LaneState → Nat → LaneState
  | _, s, 0 => s
  | inp, s, n + 1 => runF rom (fun k => inp (k + 1)) (stepIn rom s (inp 0)) n

theorem runF_zero (rom : BitVec 6 → BitVec 16) (inp : Nat → LaneIn) (s : LaneState) :
    runF rom inp s 0 = s := rfl

theorem runF_succ (rom : BitVec 6 → BitVec 16) (inp : Nat → LaneIn) (s : LaneState) (n : Nat) :
    runF rom inp s (n + 1) = runF rom (fun k => inp (k + 1)) (stepIn rom s (inp 0)) n := rfl

/-- Running `n` then `m` cycles is running `n + m` cycles; the second run sees the inputs from
    cycle `n` on. This is what lets frame theorems be chained. -/
theorem runF_add (rom : BitVec 6 → BitVec 16) (inp : Nat → LaneIn) (s : LaneState) (n m : Nat) :
    runF rom inp s (n + m) = runF rom (fun k => inp (k + n)) (runF rom inp s n) m := by
  induction n generalizing inp s with
  | zero => simp [runF_zero]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, runF_succ, runF_succ, ih]
    simp only [Nat.add_assoc]

/-- Output pin `i` (bit `i` of `outPin`). -/
def pinOut (s : LaneState) (i : Nat) : BitVec 1 := BitVec.extractLsb' i 1 s.outPin
/-- Output enable `i` (bit `i` of `outOe`). -/
def oeOut (s : LaneState) (i : Nat) : BitVec 1 := BitVec.extractLsb' i 1 s.outOe
/-- Input pin `i` as the lane sees it. -/
def pinIn (i : LaneIn) (k : Nat) : BitVec 1 := BitVec.extractLsb' k 1 i.inPin

/-- One symbolic cycle: unfold `runF` once and evaluate `stepLane` on the (literal) instruction
    word, folding every constant. Extra simp lemmas, such as the program's `*_words` lemma and
    facts about the inputs, go in brackets. -/
macro "lane_step" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  rw [runF_succ];
  simp only [stepIn, romOf, stepLane, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE,
    Op.OUTBIT, Op.INBIT, Op.WAITPIN, Op.JMP, Op.DJNZ, Op.WAITR, Op.EVTOUT, Op.WAITEVT, Op.CODEC,
    AluSub.MOV, AluSub.ADD, AluSub.SUB, AluSub.AND, AluSub.OR, AluSub.XOR, AluSub.INC, AluSub.DEC,
    AluSub.SHL, AluSub.SHR, AluSub.SHLC, AluSub.SHRC, AluSub.NOT, AluSub.CMPEQ, AluSub.CMPLT,
    setReg, getReg, getBit4, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    BitVec.reduceExtractLsb', BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceBNe,
    BitVec.reduceBEq, BitVec.reduceToNat, BitVec.reduceAppend, BitVec.reduceAnd, BitVec.reduceOr,
    BitVec.reduceNot, BitVec.reduceXOr, List.getD_cons_succ, List.getD_cons_zero,
    bne_self_eq_false, beq_self_eq_true, Nat.reduceAdd, Nat.add_assoc, Bool.true_and,
    Bool.and_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, $xs,*]))

end Plumb.Firmware
