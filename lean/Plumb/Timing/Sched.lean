import Plumb.Timing.Abstract

/-!
# Edge schedules with control flow, for every program (`Plumb.Timing.Sched`)

`Plumb.Proofs.ExactTiming` gives exact timing for straight-line blocks; `Plumb.Timing.Abstract.seg`
follows one deterministic path. This module covers whole programs with control flow: `DJNZ`
loops with a known counter, jumps on known *and unknown* values, `WAITR` on a known register,
the ALU, `CODEC`, `WAITEVT` and all `HOST_IO` forms, and the external waits.

## Segments

A **stop** instruction is one whose release the lane does not control:

* `WAITPIN` (waits on a pin), `WAITEVT` mode 0 (waits on another lane);
* `HOST_RX` (`HOST_IO` sub 1: whether the host FIFO holds a byte), unless its address is listed in
  `Spec.valid`, where the FIFO is *assumed* non-empty (the theorem then has that hypothesis);
* `JMP` to itself (a halt: the lane idles there for ever);
* any address listed in `Spec.heads` (to cut a loop that has no wait: a polling loop, a loop whose
  trip count comes from the host, a free-running generator). A head adds no assumption: it only
  restarts the segment clock, so each iteration is bounded separately.

A **pin write** is `SETPIN`, `SETOE`, `OUTBIT` or `HOST_IO` sub 3: the only instructions that can
change `outPin` / `outOe` (`pins_hold`).

The **monitor** (`monRun`) is a concrete function of the run: the address `tag` of the last stop
instruction the lane issued, the cycles `c` since that issue (the *segment offset*: cycle 0 is
the cycle the wait released, or the `HOST_RX` read the FIFO), and the cycles `g` since the last
stop or pin-write issue (the *gap*).

## The analysis and its certificate

A certificate (`Node` array) is a finite graph of abstract states (`AState`, as in
`Plumb.Timing.Abstract`), each with a tag and two cycle intervals `[lo, hi]` (segment offset) and
`[glo, ghi]` (gap), and successor indices. `checkCert` checks it locally: for every node, every
abstract successor (`asucc`: both outcomes of a branch on an unknown value, both outcomes of a
wait — stall or release — and both outcomes of a `HOST_RX` — byte or empty) is covered (`ALe`) by
one of the listed successor nodes, and the intervals and tags step as the monitor does. A loop that
does not pass through a stop instruction makes `hi` grow around the cycle, so no certificate
exists for it: data-dependent loops are rejected, not approximated. Who builds the certificate
(`Plumb.Timing.SchedBuild`, unverified) does not matter.

## Soundness, for every program

`cert_sound`: if `checkCert rom sp cert = true`, then for **every** input sequence (pins, event
bus, host FIFO, codec response — whatever the other lanes run) and every start state described
by a node, on **every** cycle `τ` the lane's state is described by some node whose tag is the
monitor's tag and whose intervals contain the monitor's offset and gap. The only hypothesis on
the inputs is that the FIFO holds a byte whenever the lane issues `HOST_RX` at an address in
`sp.valid` (none for `valid = []`).

Corollaries: `sched_edge` (every change of the lane's output pins or enables, at cycle `τ + 1`,
comes from a pin write issued at `τ` at a node whose `[lo, hi]` contains its segment offset and
whose `[glo, ghi]` contains the gap since the previous write of the segment), `clock_bounded`
(the lane issues a stop instruction at least every `maxHi cert` cycles), and `cert_from_reset`.
The chip and RTL versions, for any lane, are in `Plumb.Timing.SchedChip`.
-/

namespace Plumb.Timing

open Plumb.Spec Plumb.Firmware

/-! ## Order and forgetting on abstract states -/

/-- `x ⊑ y`: `y` describes everything `x` describes. (Written with `Nat` equality tests rather
    than `DecidableEq`, so the kernel evaluates it quickly: `Plumb.Timing.SchedKernel`.) -/
def AVal.le : AVal → AVal → Bool
  | _, .top => true
  | .const u, .const v => u.toNat == v.toNat
  | .rx k, .rx k' => k == k'
  | _, _ => false

def ABit.le : ABit → ABit → Bool
  | _, .top => true
  | .const u, .const v => u.toNat == v.toNat
  | .rxBit k, .rxBit k' => k == k'
  | _, _ => false

theorem AVal.le_sound {byte : BitVec 8} {x y : AVal} {v : BitVec 8} (h : x.le y = true)
    (hx : x.Approx byte v) : y.Approx byte v := by
  cases y with
  | top => trivial
  | const w =>
    cases x with
    | const u =>
      simp only [AVal.le, beq_iff_eq] at h
      have : u = w := BitVec.eq_of_toNat_eq h
      subst this; exact hx
    | _ => simp [AVal.le] at h
  | rx k =>
    cases x with
    | rx k' => simp only [AVal.le, beq_iff_eq] at h; subst h; exact hx
    | _ => simp [AVal.le] at h

theorem ABit.le_sound {byte : BitVec 8} {x y : ABit} {v : BitVec 1} (h : x.le y = true)
    (hx : x.Approx byte v) : y.Approx byte v := by
  cases y with
  | top => trivial
  | const w =>
    cases x with
    | const u =>
      simp only [ABit.le, beq_iff_eq] at h
      have : u = w := BitVec.eq_of_toNat_eq h
      subst this; exact hx
    | _ => simp [ABit.le] at h
  | rxBit k =>
    cases x with
    | rxBit k' => simp only [ABit.le, beq_iff_eq] at h; subst h; exact hx
    | _ => simp [ABit.le] at h

/-- A property of the four indices of a 4-entry table. -/
def all4 (f : BitVec 2 → Bool) : Bool := f 0#2 && f 1#2 && f 2#2 && f 3#2

theorem all4_spec {f : BitVec 2 → Bool} (h : all4 f = true) : ∀ j, f j = true := by
  simp only [all4, Bool.and_eq_true] at h
  intro j
  rcases bv2_cases j with rfl | rfl | rfl | rfl <;> simp_all

/-- `a ⊑ b` on abstract lane states: same `pc` and `delay`, every other field of `b` describes
    the matching field of `a`. -/
def ALe (a b : AState) : Bool :=
  a.pc == b.pc && a.delay == b.delay && all4 (fun j => (a.reg j).le (b.reg j)) &&
  a.carry.le b.carry && all4 (fun j => (a.out j).le (b.out j)) &&
  all4 (fun j => (a.oe j).le (b.oe j))

theorem approx_mono {byte : BitVec 8} {a b : AState} {s : LaneState} (h : ALe a b = true)
    (hA : Approx byte a s) : Approx byte b s := by
  simp only [ALe, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hpc, hd⟩, hr⟩, hc⟩, ho⟩, he⟩ := h
  exact ⟨hA.pc.trans hpc, hA.delay.trans hd,
    fun j => AVal.le_sound (all4_spec hr j) (hA.reg j), ABit.le_sound hc hA.carry,
    fun j => ABit.le_sound (all4_spec ho j) (hA.out j),
    fun j => ABit.le_sound (all4_spec he j) (hA.oe j)⟩

/-- Forget what the abstract state says about the triggering byte (before reading a new one). -/
def AVal.forget : AVal → AVal
  | .rx _ => .top
  | v => v

def ABit.forget : ABit → ABit
  | .rxBit _ => .top
  | b => b

def AState.forget (a : AState) : AState :=
  { a with reg := fun j => (a.reg j).forget, carry := a.carry.forget
           out := fun j => (a.out j).forget, oe := fun j => (a.oe j).forget }

theorem AVal.forget_sound {byte byte' : BitVec 8} {x : AVal} {v : BitVec 8}
    (h : x.Approx byte v) : x.forget.Approx byte' v := by
  cases x <;> simp_all [AVal.forget, AVal.Approx]

theorem ABit.forget_sound {byte byte' : BitVec 8} {x : ABit} {v : BitVec 1}
    (h : x.Approx byte v) : x.forget.Approx byte' v := by
  cases x <;> simp_all [ABit.forget, ABit.Approx]

theorem approx_forget {byte : BitVec 8} (byte' : BitVec 8) {a : AState} {s : LaneState}
    (hA : Approx byte a s) : Approx byte' a.forget s :=
  ⟨hA.pc, hA.delay, fun j => AVal.forget_sound (hA.reg j), ABit.forget_sound hA.carry,
    fun j => ABit.forget_sound (hA.out j), fun j => ABit.forget_sound (hA.oe j)⟩

/-! ## The ALU, as `stepLane` computes it -/

/-- The ALU result `stepLane` writes to `rd`. -/
def aluR (sub : BitVec 4) (vrd vrs : BitVec 8) (c : BitVec 1) : BitVec 8 :=
  let add9 := (0#1 ++ vrd) + (0#1 ++ vrs)
  let inc9 := (0#1 ++ vrd) + 1#9
  if sub == AluSub.MOV then vrs
  else if sub == AluSub.ADD then BitVec.extractLsb' 0 8 add9
  else if sub == AluSub.SUB then vrd - vrs
  else if sub == AluSub.AND then vrd &&& vrs
  else if sub == AluSub.OR  then vrd ||| vrs
  else if sub == AluSub.XOR then vrd ^^^ vrs
  else if sub == AluSub.INC then BitVec.extractLsb' 0 8 inc9
  else if sub == AluSub.DEC then vrd - 1#8
  else if sub == AluSub.SHL then (BitVec.extractLsb' 0 7 vrd) ++ 0#1
  else if sub == AluSub.SHR then 0#1 ++ (BitVec.extractLsb' 1 7 vrd)
  else if sub == AluSub.SHLC then (BitVec.extractLsb' 0 7 vrd) ++ c
  else if sub == AluSub.SHRC then c ++ (BitVec.extractLsb' 1 7 vrd)
  else if sub == AluSub.NOT then ~~~vrd
  else vrd

/-- The carry `stepLane` leaves after an ALU instruction. -/
def aluC (sub : BitVec 4) (vrd vrs : BitVec 8) (c : BitVec 1) (imm : BitVec 8) : BitVec 1 :=
  let add9 := (0#1 ++ vrd) + (0#1 ++ vrs)
  let inc9 := (0#1 ++ vrd) + 1#9
  if sub == AluSub.ADD then BitVec.extractLsb' 8 1 add9
  else if sub == AluSub.SUB then if BitVec.ult vrd vrs then 1#1 else 0#1
  else if sub == AluSub.INC then BitVec.extractLsb' 8 1 inc9
  else if sub == AluSub.DEC then if vrd == 0#8 then 1#1 else 0#1
  else if sub == AluSub.SHL then BitVec.extractLsb' 7 1 vrd
  else if sub == AluSub.SHR then BitVec.extractLsb' 0 1 vrd
  else if sub == AluSub.SHLC then BitVec.extractLsb' 7 1 vrd
  else if sub == AluSub.SHRC then BitVec.extractLsb' 0 1 vrd
  else if sub == AluSub.CMPEQ then if vrd == vrs then 1#1 else 0#1
  else if sub == AluSub.CMPLT then if BitVec.ult vrd vrs then 1#1 else 0#1
  else if sub == AluSub.SETC then BitVec.extractLsb' 4 1 imm
  else c

/-- `MOV` copies `rs`. -/
def subMov (sub : BitVec 4) : Bool := sub == 0#4
/-- `CMPEQ`, `CMPLT`, `SETC` leave `rd` unchanged. -/
def subKeepsRd (sub : BitVec 4) : Bool := sub == 13#4 || sub == 14#4 || sub == 15#4
/-- `MOV`, `AND`, `OR`, `XOR`, `NOT` leave the carry unchanged. -/
def subKeepsC (sub : BitVec 4) : Bool :=
  sub == 0#4 || sub == 3#4 || sub == 4#4 || sub == 5#4 || sub == 12#4

theorem aluR_mov {sub : BitVec 4} (h : subMov sub = true) (u v : BitVec 8) (c : BitVec 1) :
    aluR sub u v c = v := by
  simp only [subMov, beq_iff_eq] at h; subst h; rfl

theorem aluR_keep {sub : BitVec 4} (h : subKeepsRd sub = true) (u v : BitVec 8) (c : BitVec 1) :
    aluR sub u v c = u := by
  simp only [subKeepsRd, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> rfl

theorem aluC_keep {sub : BitVec 4} (h : subKeepsC sub = true) (u v : BitVec 8) (c : BitVec 1)
    (imm : BitVec 8) : aluC sub u v c imm = c := by
  simp only [subKeepsC, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;> rfl

theorem aluC_setc (u v : BitVec 8) (c : BitVec 1) (imm : BitVec 8) :
    aluC 15#4 u v c imm = BitVec.extractLsb' 4 1 imm := rfl

/-- The ALU operations that read `rs`. -/
def needY (sub : BitVec 4) : Bool :=
  sub == 0#4 || sub == 1#4 || sub == 2#4 || sub == 3#4 || sub == 4#4 || sub == 5#4 ||
    sub == 13#4 || sub == 14#4

/-- The ALU operations whose result reads the carry (`SHLC`, `SHRC`). -/
def needC (sub : BitVec 4) : Bool := sub == 10#4 || sub == 11#4

theorem aluR_indep_y {sub : BitVec 4} (h : needY sub = false) (u v v' : BitVec 8) (c : BitVec 1) :
    aluR sub u v c = aluR sub u v' c := by
  rcases bv4_cases sub with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' <;> subst h' <;> simp [needY] at h <;> rfl

theorem aluR_indep_c {sub : BitVec 4} (h : needC sub = false) (u v : BitVec 8) (c c' : BitVec 1) :
    aluR sub u v c = aluR sub u v c' := by
  rcases bv4_cases sub with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' <;> subst h' <;> simp [needC] at h <;> rfl

theorem aluC_indep_y {sub : BitVec 4} (h : needY sub = false) (u v v' : BitVec 8) (c : BitVec 1)
    (imm : BitVec 8) : aluC sub u v c imm = aluC sub u v' c imm := by
  rcases bv4_cases sub with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' <;> subst h' <;> simp [needY] at h <;> rfl

theorem aluC_indep_c {sub : BitVec 4} (h : subKeepsC sub = false) (u v : BitVec 8) (c c' : BitVec 1)
    (imm : BitVec 8) : aluC sub u v c imm = aluC sub u v c' imm := by
  rcases bv4_cases sub with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' <;> subst h' <;> simp [subKeepsC] at h <;> rfl

/-- The inputs of ALU operation `sub`, when the analysis knows the ones it reads (an input the
    operation does not read is replaced by 0). -/
def known3 (sub : BitVec 4) (x y : AVal) (c : ABit) : Option (BitVec 8 × BitVec 8 × BitVec 1) :=
  match x.known, (if needY sub then y.known else some 0#8),
      (if needC sub then c.known else some 0#1) with
  | some u, some v, some b => some (u, v, b)
  | _, _, _ => none

theorem known3_sound {byte : BitVec 8} {sub : BitVec 4} {x y : AVal} {c : ABit} {u v : BitVec 8}
    {b : BitVec 1} {xu yv : BitVec 8} {cb : BitVec 1}
    (h : known3 sub x y c = some (u, v, b)) (hx : x.Approx byte xu) (hy : y.Approx byte yv)
    (hc : c.Approx byte cb) (imm : BitVec 8) :
    aluR sub xu yv cb = aluR sub u v b ∧
    (subKeepsC sub = false → aluC sub xu yv cb imm = aluC sub u v b imm) := by
  unfold known3 at h
  split at h
  · rename_i u' v' b' h1 h2 h3
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have ex := AVal.known_sound h1 hx
    subst ex
    have ey : aluR sub xu yv cb = aluR sub xu v' cb ∧ aluC sub xu yv cb imm = aluC sub xu v' cb imm := by
      cases hY : needY sub
      · exact ⟨aluR_indep_y hY _ _ _ _, aluC_indep_y hY _ _ _ _ _⟩
      · simp only [hY, if_true] at h2
        rw [AVal.known_sound h2 hy]; exact ⟨rfl, rfl⟩
    refine ⟨ey.1.trans ?_, fun hk => ey.2.trans (aluC_indep_c hk _ _ _ _ _)⟩
    cases hC : needC sub
    · exact aluR_indep_c hC _ _ _ _
    · simp only [hC, if_true] at h3
      rw [ABit.known_sound h3 hc]
  · simp at h

/-- Abstract ALU instruction (`delay = 0`, opcode `ALU`). -/
def aluA (a : AState) (inst : BitVec 16) : AState :=
  let rd := BitVec.extractLsb' 10 2 inst
  let rs := BitVec.extractLsb' 8 2 inst
  let imm := BitVec.extractLsb' 0 8 inst
  let sub := BitVec.extractLsb' 0 4 imm
  let x := a.reg rd
  let y := a.reg rs
  let res : AVal :=
    if subMov sub then y
    else if subKeepsRd sub then x
    else match known3 sub x y a.carry with
      | some (u, v, b) => .const (aluR sub u v b)
      | none => .top
  let cy : ABit :=
    if subKeepsC sub then a.carry
    else if sub == 15#4 then .const (BitVec.extractLsb' 4 1 imm)
    else match known3 sub x y a.carry with
      | some (u, v, b) => .const (aluC sub u v b imm)
      | none => .top
  { a with pc := a.pc + 1#6, carry := cy, reg := upd a.reg rd res }

/-- Abstract `ADDI`. -/
def addiA (a : AState) (inst : BitVec 16) : AState :=
  let rd := BitVec.extractLsb' 10 2 inst
  let imm := BitVec.extractLsb' 0 8 inst
  match (a.reg rd).known with
  | some u =>
    let add9 := (0#1 ++ u) + (0#1 ++ imm)
    { a with pc := a.pc + 1#6, carry := .const (BitVec.extractLsb' 8 1 add9),
             reg := upd a.reg rd (.const (BitVec.extractLsb' 0 8 add9)) }
  | none => { a with pc := a.pc + 1#6, carry := .top, reg := upd a.reg rd .top }

/-- The pins / enables `HOST_IO` sub 3 loads from a register: bits `[3:0]` / `[7:4]`. -/
def nibA (v : AVal) (lo : Nat) (j : BitVec 2) : ABit :=
  match v.known with
  | some x => .const (getBit4 (BitVec.extractLsb' lo 4 x) j)
  | none => .top

/-! ## Instruction classes -/

def opOfI (inst : BitVec 16) : BitVec 4 := BitVec.extractLsb' 12 4 inst

/-- The instructions that can change `outPin` / `outOe`. -/
def isWrite (inst : BitVec 16) : Bool :=
  let op := BitVec.extractLsb' 12 4 inst
  op == Op.SETPIN || op == Op.SETOE || op == Op.OUTBIT ||
    (op == Op.HOST_IO && BitVec.extractLsb' 8 2 inst == 3#2)

/-- What the analysis is told about a program: extra segment heads, and the `HOST_RX` addresses
    at which the host FIFO is assumed non-empty. -/
structure Spec where
  heads : List (BitVec 6) := []
  valid : List (BitVec 6) := []
  deriving Repr

/-- A stop instruction: an external wait, a `HOST_RX` not assumed valid, a halt (`JMP` to
    itself), or a listed head. Stops only restart the segment clock; no proof depends on which
    addresses are stops. -/
def isStop (rom : BitVec 6 → BitVec 16) (sp : Spec) (pc : BitVec 6) : Bool :=
  let inst := rom pc
  let op := BitVec.extractLsb' 12 4 inst
  sp.heads.contains pc || op == Op.WAITPIN ||
    (op == Op.JMP && BitVec.extractLsb' 10 2 inst == 0#2 && BitVec.extractLsb' 0 6 inst == pc) ||
    (op == Op.WAITEVT && BitVec.extractLsb' 10 2 inst == 0#2) ||
    (op == Op.HOST_IO && BitVec.extractLsb' 8 2 inst == 1#2 && !sp.valid.contains pc)

/-! ## Abstract successors -/

/-- Every abstract state the lane can be in one cycle after `a`, or `none` if the analysis
    cannot follow it (`WAITR` on an unknown register). Unlike `astep`, a branch on an unknown value
    yields both outcomes, a wait yields stall and release, and `HOST_RX` yields byte and empty
    (only byte at an address in `valid`). -/
def asucc (rom : BitVec 6 → BitVec 16) (valid : List (BitVec 6)) (a : AState) :
    Option (List AState) :=
  if a.delay != 0#8 then (astep rom false a).map (fun x => [x])
  else
    let inst := rom a.pc
    let op  := BitVec.extractLsb' 12 4 inst
    let rd  := BitVec.extractLsb' 10 2 inst
    let rs  := BitVec.extractLsb' 8 2 inst
    let imm := BitVec.extractLsb' 0 8 inst
    let pc1 := a.pc + 1#6
    let base : AState := { a with pc := pc1 }
    if op == Op.ALU then some [aluA a inst]
    else if op == Op.ADDI then some [addiA a inst]
    else if op == Op.WAITPIN then some [a, { base with delay := imm }]
    else if op == Op.JMP then
      match astep rom false a with
      | some x => some [x]
      | none => some [{ base with pc := BitVec.extractLsb' 0 6 imm }, base]
    else if op == Op.DJNZ then
      match astep rom false a with
      | some x => some [x]
      | none => some [{ base with pc := BitVec.extractLsb' 0 6 imm, reg := upd a.reg rd .top },
                      { base with reg := upd a.reg rd (.const 0#8) }]
    else if op == Op.WAITEVT then
      if rd == 0#2 then some [a, base]
      else if rd == 1#2 then some [{ base with carry := .top }]
      else some [{ base with reg := upd a.reg 3#2 .top }]
    else if op == Op.CODEC then
      some [{ base with carry := .top, reg := upd (upd a.reg rd .top) 3#2 .top }]
    else if op == Op.HOST_IO then
      if rs == 1#2 then
        let f := a.forget
        let got : AState := { f with pc := pc1, reg := upd f.reg rd (.rx 0), carry := .const 1#1 }
        let empty : AState := { base with reg := upd a.reg rd .top, carry := .const 0#1 }
        some (if valid.contains a.pc then [got] else [got, empty])
      else if rs == 3#2 then
        some [{ base with out := nibA (a.reg rd) 0, oe := nibA (a.reg rd) 4 }]
      else (astep rom false a).map (fun x => [x])
    else (astep rom false a).map (fun x => [x])

/-! ## Concrete steps, one opcode at a time -/

/-- The fields every executed instruction sets the same way. -/
def baseOf (s : LaneState) (i : LaneIn) : LaneState :=
  { s with pc := s.pc + 1#6, evtOut := 0#4, prevInPin := i.inPin, hostTxVld := 0#1 }

section concrete

variable {rom : BitVec 6 → BitVec 16} {s : LaneState} {i : LaneIn}

theorem stepIn_alu (hd : s.delay = 0#8) (hop : BitVec.extractLsb' 12 4 (rom s.pc) = Op.ALU) :
    stepIn rom s i =
      setReg { baseOf s i with
        carry := aluC (BitVec.extractLsb' 0 4 (BitVec.extractLsb' 0 8 (rom s.pc)))
          (getReg s (BitVec.extractLsb' 10 2 (rom s.pc))) (getReg s (BitVec.extractLsb' 8 2 (rom s.pc)))
          s.carry (BitVec.extractLsb' 0 8 (rom s.pc)) }
        (BitVec.extractLsb' 10 2 (rom s.pc))
        (aluR (BitVec.extractLsb' 0 4 (BitVec.extractLsb' 0 8 (rom s.pc)))
          (getReg s (BitVec.extractLsb' 10 2 (rom s.pc))) (getReg s (BitVec.extractLsb' 8 2 (rom s.pc)))
          s.carry) := by
  have hd' : (s.delay != 0#8) = false := by simp [hd]
  unfold stepIn
  generalize rom s.pc = inst at hop ⊢
  simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd', hop,
    Op.NOP, Op.LDI, Op.ALU, BitVec.reduceBEq, if_true]
  rfl

theorem stepIn_addi (hd : s.delay = 0#8) (hop : BitVec.extractLsb' 12 4 (rom s.pc) = Op.ADDI) :
    stepIn rom s i =
      setReg { baseOf s i with
        carry := BitVec.extractLsb' 8 1 ((0#1 ++ getReg s (BitVec.extractLsb' 10 2 (rom s.pc))) +
          (0#1 ++ BitVec.extractLsb' 0 8 (rom s.pc))) }
        (BitVec.extractLsb' 10 2 (rom s.pc))
        (BitVec.extractLsb' 0 8 ((0#1 ++ getReg s (BitVec.extractLsb' 10 2 (rom s.pc))) +
          (0#1 ++ BitVec.extractLsb' 0 8 (rom s.pc)))) := by
  have hd' : (s.delay != 0#8) = false := by simp [hd]
  unfold stepIn
  generalize rom s.pc = inst at hop ⊢
  simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd', hop,
    Op.NOP, Op.LDI, Op.ALU, Op.ADDI, BitVec.reduceBEq, if_true]
  rfl

theorem stepIn_jmp (hd : s.delay = 0#8) (hop : BitVec.extractLsb' 12 4 (rom s.pc) = Op.JMP) :
    ∃ t : Bool, stepIn rom s i =
      { baseOf s i with pc := if t then BitVec.extractLsb' 0 6 (BitVec.extractLsb' 0 8 (rom s.pc))
                              else s.pc + 1#6 } := by
  have hd' : (s.delay != 0#8) = false := by simp [hd]
  unfold stepIn
  generalize rom s.pc = inst at hop ⊢
  simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd', hop,
    Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN,
    Op.JMP, BitVec.reduceBEq, if_true]
  exact ⟨_, rfl⟩

theorem stepIn_djnz (hd : s.delay = 0#8) (hop : BitVec.extractLsb' 12 4 (rom s.pc) = Op.DJNZ) :
    stepIn rom s i =
      setReg { baseOf s i with
        pc := if (getReg s (BitVec.extractLsb' 10 2 (rom s.pc)) - 1#8) != 0#8
              then BitVec.extractLsb' 0 6 (BitVec.extractLsb' 0 8 (rom s.pc)) else s.pc + 1#6 }
        (BitVec.extractLsb' 10 2 (rom s.pc)) (getReg s (BitVec.extractLsb' 10 2 (rom s.pc)) - 1#8) := by
  have hd' : (s.delay != 0#8) = false := by simp [hd]
  unfold stepIn
  generalize rom s.pc = inst at hop ⊢
  simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd', hop,
    Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN,
    Op.JMP, Op.DJNZ, BitVec.reduceBEq, if_true]
  rfl

theorem stepIn_waitevt (hd : s.delay = 0#8) (hop : BitVec.extractLsb' 12 4 (rom s.pc) = Op.WAITEVT) :
    stepIn rom s i =
      (if BitVec.extractLsb' 10 2 (rom s.pc) == 0#2 then
        (if (i.evtIn &&& BitVec.extractLsb' 0 4 (BitVec.extractLsb' 0 8 (rom s.pc))) != 0#4
         then baseOf s i else { baseOf s i with pc := s.pc })
      else if BitVec.extractLsb' 10 2 (rom s.pc) == 1#2 then
        { baseOf s i with carry :=
            if (i.evtIn &&& BitVec.extractLsb' 0 4 (BitVec.extractLsb' 0 8 (rom s.pc))) != 0#4
            then 1#1 else 0#1 }
      else { baseOf s i with r3 := 0#4 ++ i.evtIn }) := by
  have hd' : (s.delay != 0#8) = false := by simp [hd]
  unfold stepIn
  generalize rom s.pc = inst at hop ⊢
  simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd', hop,
    Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN,
    Op.JMP, Op.DJNZ, Op.WAITR, Op.EVTOUT, Op.WAITEVT, BitVec.reduceBEq, if_true]
  rfl

theorem stepIn_codec (hd : s.delay = 0#8) (hop : BitVec.extractLsb' 12 4 (rom s.pc) = Op.CODEC) :
    let s' := stepIn rom s i
    s'.pc = s.pc + 1#6 ∧ s'.delay = 0#8 ∧ s'.outPin = s.outPin ∧ s'.outOe = s.outOe ∧
    ∀ j, j ≠ BitVec.extractLsb' 10 2 (rom s.pc) → j ≠ 3#2 → getReg s' j = getReg s j := by
  intro s'
  have h : stepIn rom s i = (
      let cmd := BitVec.extractLsb' 0 4 (BitVec.extractLsb' 0 8 (rom s.pc))
      let rd := BitVec.extractLsb' 10 2 (rom s.pc)
      if cmd == CodecCmd.FEED then
        { baseOf s i with carry := i.cresp.outBit
                          r3 := (BitVec.extractLsb' 1 7 s.r3) ++ i.cresp.stuffReq }
      else if (cmd == CodecCmd.CRC_LO) || (cmd == CodecCmd.CRC_B2) then
        setReg (baseOf s i) rd i.cresp.crcLo
      else if (cmd == CodecCmd.CRC_HI) || (cmd == CodecCmd.CRC_B3) then
        setReg (baseOf s i) rd i.cresp.crcHi
      else if (cmd == CodecCmd.NRZI_DEC) || (cmd == CodecCmd.STUFF_BIT) ||
          (cmd == CodecCmd.CRC_RAW) then
        { baseOf s i with carry := i.cresp.outBit }
      else baseOf s i) := by
    have hd' : (s.delay != 0#8) = false := by simp [hd]
    unfold stepIn
    generalize rom s.pc = inst at hop ⊢
    simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd', hop,
      Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN,
      Op.JMP, Op.DJNZ, Op.WAITR, Op.EVTOUT, Op.WAITEVT, Op.CODEC, BitVec.reduceBEq, if_true]
    rfl
  have hs : s' = stepIn rom s i := rfl
  rw [hs, h]
  simp only
  generalize BitVec.extractLsb' 10 2 (rom s.pc) = rd
  generalize BitVec.extractLsb' 0 4 (BitVec.extractLsb' 0 8 (rom s.pc)) = cmd
  repeat' split
  all_goals refine ⟨by simp [baseOf, setReg], by simp [baseOf, setReg, hd],
    by simp [baseOf, setReg], by simp [baseOf, setReg], fun j h1 h3 => ?_⟩ <;>
  first
  | (rw [getReg_setReg]; simp [h1, baseOf, getReg])
  | (rcases bv2_cases j with rfl | rfl | rfl | rfl <;> simp_all [baseOf, getReg])

theorem stepIn_hostrx (hd : s.delay = 0#8) (hop : BitVec.extractLsb' 12 4 (rom s.pc) = Op.HOST_IO)
    (hrs : BitVec.extractLsb' 8 2 (rom s.pc) = 1#2) :
    stepIn rom s i = setReg { baseOf s i with carry := i.hostRxVld }
      (BitVec.extractLsb' 10 2 (rom s.pc)) i.hostRx := by
  have hd' : (s.delay != 0#8) = false := by simp [hd]
  unfold stepIn
  generalize rom s.pc = inst at hop hrs ⊢
  simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd', hop,
    hrs, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN,
    Op.JMP, Op.DJNZ, Op.WAITR, Op.EVTOUT, Op.WAITEVT, Op.CODEC, BitVec.reduceBEq, if_true]
  rfl

theorem stepIn_hostout (hd : s.delay = 0#8) (hop : BitVec.extractLsb' 12 4 (rom s.pc) = Op.HOST_IO)
    (hrs : BitVec.extractLsb' 8 2 (rom s.pc) = 3#2) :
    stepIn rom s i = { baseOf s i with
      outPin := BitVec.extractLsb' 0 4 (getReg s (BitVec.extractLsb' 10 2 (rom s.pc)))
      outOe  := BitVec.extractLsb' 4 4 (getReg s (BitVec.extractLsb' 10 2 (rom s.pc))) } := by
  have hd' : (s.delay != 0#8) = false := by simp [hd]
  unfold stepIn
  generalize rom s.pc = inst at hop hrs ⊢
  simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd', hop,
    hrs, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN,
    Op.JMP, Op.DJNZ, Op.WAITR, Op.EVTOUT, Op.WAITEVT, Op.CODEC, BitVec.reduceBEq]
  rfl

end concrete

theorem getReg_r3 (s : LaneState) (x : BitVec 8) (j : BitVec 2) :
    getReg { s with r3 := x } j = if j == 3#2 then x else getReg s j := by
  rcases bv2_cases j with rfl | rfl | rfl | rfl <;> rfl

theorem getReg_base (s : LaneState) (i : LaneIn) (j : BitVec 2) :
    getReg (baseOf s i) j = getReg s j := by
  rcases bv2_cases j with rfl | rfl | rfl | rfl <;> rfl

/-! ## Soundness of `asucc` -/

theorem regs_of {byte : BitVec 8} {f : BitVec 2 → AVal} {s t : LaneState}
    (h : ∀ j, (f j).Approx byte (getReg s j)) (h0 : t.r0 = s.r0) (h1 : t.r1 = s.r1)
    (h2 : t.r2 = s.r2) (h3 : t.r3 = s.r3) : ∀ j, (f j).Approx byte (getReg t j) := by
  intro j
  have := h j
  rcases bv2_cases j with rfl | rfl | rfl | rfl <;> simp_all [getReg]

theorem regs_upd3 {byte : BitVec 8} {f : BitVec 2 → AVal} {s t : LaneState}
    (h : ∀ j, (f j).Approx byte (getReg s j)) (h0 : t.r0 = s.r0) (h1 : t.r1 = s.r1)
    (h2 : t.r2 = s.r2) : ∀ j, (upd f 3#2 .top j).Approx byte (getReg t j) := by
  intro j
  have := h j
  rcases bv2_cases j with rfl | rfl | rfl | rfl <;> simp_all [getReg, upd, AVal.Approx]

theorem mem2_1 {α : Type} (x y : α) : x ∈ [x, y] := by simp
theorem mem2_2 {α : Type} (x y : α) : y ∈ [x, y] := by simp

/-- The state after an executed instruction that touches only `pc` and the untracked fields. -/
theorem getReg_basePc (s : LaneState) (i : LaneIn) (p : BitVec 6) (j : BitVec 2) :
    getReg { baseOf s i with pc := p } j = getReg s j := by
  rcases bv2_cases j with rfl | rfl | rfl | rfl <;> rfl

theorem approx_base {byte : BitVec 8} {a : AState} {s : LaneState} (i : LaneIn)
    (hA : Approx byte a s) (hd : a.delay = 0#8) (p : BitVec 6) :
    Approx byte { a with pc := p } { baseOf s i with pc := p } :=
  ⟨rfl, by simp [baseOf, hA.delay, hd], fun j => by rw [getReg_basePc]; exact hA.reg j,
    hA.carry, hA.out, hA.oe⟩

theorem nibA_sound {byte : BitVec 8} {v : AVal} {x : BitVec 8} (hx : v.Approx byte x) (lo : Nat)
    (j : BitVec 2) : (nibA v lo j).Approx byte (getBit4 (BitVec.extractLsb' lo 4 x) j) := by
  unfold nibA
  split
  · next w hw => rw [AVal.known_sound hw hx]; rfl
  · trivial

/-- **One cycle, every outcome.** If `asucc` returns `l`, then for every concrete state `a`
    describes and every input (with the FIFO non-empty when the lane issues `HOST_RX` at an
    address in `valid`), the next concrete state is described by some member of `l`. -/
theorem asucc_sound {rom : BitVec 6 → BitVec 16} {valid : List (BitVec 6)} {a : AState}
    {l : List AState} {s : LaneState} {i : LaneIn} {byte : BitVec 8}
    (h : asucc rom valid a = some l) (hA : Approx byte a s)
    (hv : s.delay = 0#8 → valid.contains s.pc = true → i.hostRxVld = 1#1) :
    ∃ a' ∈ l, ∃ byte', Approx byte' a' (stepIn rom s i) := by
  unfold asucc at h
  by_cases hd : a.delay = 0#8
  rotate_left
  · have hd' : (a.delay != 0#8) = true := by simpa using hd
    simp only [hd', if_true, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x, List.mem_singleton_self _, byte, astep_sound hx hA (by simp)⟩
  have hsd : s.delay = 0#8 := hA.delay.trans hd
  have hpc := hA.pc
  have hd'' : (a.delay != 0#8) = false := by simp [hd]
  simp only [hd'', Bool.false_eq_true, if_false] at h
  -- name the instruction fields
  have hrom : rom s.pc = rom a.pc := by rw [hpc]
  generalize hinst : rom a.pc = inst at h
  have hsi : rom s.pc = inst := hrom.trans hinst
  -- the default: `astep` without first-cycle assumption
  have dflt : (astep rom false a).map (fun x => [x]) = some l →
      ∃ a' ∈ l, ∃ byte', Approx byte' a' (stepIn rom s i) := by
    intro h'
    simp only [Option.map_eq_some_iff] at h'
    obtain ⟨x, hx, rfl⟩ := h'
    exact ⟨x, List.mem_singleton_self _, byte, astep_sound hx hA (by simp)⟩
  rcases bv4_cases (BitVec.extractLsb' 12 4 inst) with hop | hop | hop | hop | hop | hop | hop |
    hop | hop | hop | hop | hop | hop | hop | hop | hop <;>
  simp only [hop, Op.ALU, Op.ADDI,
    Op.WAITPIN, Op.JMP, Op.DJNZ, Op.WAITEVT, Op.CODEC, Op.HOST_IO,
    BitVec.reduceBEq, Bool.false_eq_true, if_false, if_true] at h
  · exact dflt h  -- NOP
  · exact dflt h  -- LDI
  · -- ALU
    simp only [Option.some.injEq] at h; subst h
    refine ⟨_, List.mem_singleton_self _, byte, ?_⟩
    rw [stepIn_alu hsd (by rw [hsi]; exact hop), hsi]
    simp only [aluA]
    generalize BitVec.extractLsb' 10 2 inst = rd
    generalize BitVec.extractLsb' 8 2 inst = rs
    generalize BitVec.extractLsb' 0 8 inst = imm
    have hx := hA.reg rd
    have hy := hA.reg rs
    have hc := hA.carry
    refine ⟨by simp [setReg, baseOf, hpc], by simp [setReg, baseOf, hsd, hd],
      ?_, ?_, fun j => hA.out j, fun j => hA.oe j⟩
    · apply upd_reg (regs_of hA.reg rfl rfl rfl rfl)
      split
      · next hm => rw [aluR_mov hm]; exact hy
      · split
        · next hk => rw [aluR_keep hk]; exact hx
        · split
          · next u v b hk =>
            rw [(known3_sound hk hx hy hc imm).1]; rfl
          · trivial
    · simp only [setReg]
      split
      · next hm => rw [aluC_keep hm]; exact hc
      · next hm =>
        split
        · next h15 =>
          simp only [beq_iff_eq] at h15
          rw [h15, aluC_setc]; rfl
        · split
          · next u v b hk =>
            rw [(known3_sound hk hx hy hc imm).2 (by simpa using hm)]; rfl
          · trivial
  · -- ADDI
    simp only [Option.some.injEq] at h; subst h
    refine ⟨_, List.mem_singleton_self _, byte, ?_⟩
    rw [stepIn_addi hsd (by rw [hsi]; exact hop), hsi]
    unfold addiA
    generalize BitVec.extractLsb' 10 2 inst = rd
    generalize BitVec.extractLsb' 0 8 inst = imm
    dsimp only
    split
    · next u hk =>
      rw [AVal.known_sound hk (hA.reg rd)]
      exact ⟨by simp [setReg, baseOf, hpc], by simp [setReg, baseOf, hsd, hd],
        upd_reg (regs_of hA.reg rfl rfl rfl rfl) _ _ _ rfl, rfl, hA.out, hA.oe⟩
    · exact ⟨by simp [setReg, baseOf, hpc], by simp [setReg, baseOf, hsd, hd],
        upd_reg (regs_of hA.reg rfl rfl rfl rfl) _ _ _ trivial, trivial, hA.out,
        hA.oe⟩
  · exact dflt h  -- SETPIN
  · exact dflt h  -- SETOE
  · exact dflt h  -- OUTBIT
  · exact dflt h  -- INBIT
  · -- WAITPIN: stall or release
    simp only [Option.some.injEq] at h; subst h
    by_cases hw : waitMet (rom a.pc) s.prevInPin i.inPin = true
    · have hr : astep rom true a = some { a with pc := a.pc + 1#6, delay := BitVec.extractLsb' 0 8 inst } := by
        simp only [astep, hd, bne_self_eq_false, Bool.false_eq_true, if_false, hinst, hop, Op.NOP,
          Op.LDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN, BitVec.reduceBEq, if_true]
      refine ⟨_, mem2_2 _ _, byte, astep_sound hr hA (fun _ => ⟨fun _ => ?_, fun h' => ?_⟩)⟩
      · rw [hpc]; exact hw
      · rw [hsi, hop] at h'; exact absurd h' (by decide)
    · refine ⟨a, mem2_1 _ _, byte, approx_wait_stall hA hd (by rw [hinst]; exact hop) ?_⟩
      simpa using hw
  · -- JMP
    obtain ⟨t, ht⟩ := stepIn_jmp (rom := rom) (s := s) (i := i) hsd (by rw [hsi]; exact hop)
    split at h
    · next x hx =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨x, List.mem_singleton_self _, byte, astep_sound hx hA (by simp)⟩
    · simp only [Option.some.injEq] at h; subst h
      rw [ht, hsi]
      cases t
      · exact ⟨_, mem2_2 _ _, byte, ⟨by simp [hpc], hA.delay, regs_of hA.reg rfl rfl rfl rfl,
          hA.carry, hA.out, hA.oe⟩⟩
      · exact ⟨_, mem2_1 _ _, byte, ⟨by simp, hA.delay, regs_of hA.reg rfl rfl rfl rfl,
          hA.carry, hA.out, hA.oe⟩⟩
  · -- DJNZ
    split at h
    · next x hx =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨x, List.mem_singleton_self _, byte, astep_sound hx hA (by simp)⟩
    · simp only [Option.some.injEq] at h; subst h
      rw [stepIn_djnz hsd (by rw [hsi]; exact hop), hsi]
      generalize BitVec.extractLsb' 10 2 inst = rd
      by_cases hz : (getReg s rd - 1#8) = 0#8
      · refine ⟨_, mem2_2 _ _, byte, ?_⟩
        simp only [hz, bne_self_eq_false, Bool.false_eq_true, if_false]
        exact ⟨by simp [setReg, baseOf, hpc], by simp [setReg, baseOf, hsd, hd],
          upd_reg (regs_of hA.reg rfl rfl rfl rfl) _ _ _ rfl, hA.carry, hA.out,
          hA.oe⟩
      · refine ⟨_, mem2_1 _ _, byte, ?_⟩
        have hz' : ((getReg s rd - 1#8) != 0#8) = true := by simpa using hz
        simp only [hz', if_true]
        exact ⟨by simp [setReg, baseOf], by simp [setReg, baseOf, hsd, hd],
          upd_reg (regs_of hA.reg rfl rfl rfl rfl) _ _ _ trivial, hA.carry, hA.out,
          hA.oe⟩
  · exact dflt h  -- WAITR
  · exact dflt h  -- EVTOUT
  · -- WAITEVT
    rw [stepIn_waitevt hsd (by rw [hsi]; exact hop), hsi]
    generalize BitVec.extractLsb' 10 2 inst = rd at h ⊢
    rcases bv2_cases rd with rfl | rfl | rfl | rfl <;>
      simp only [BitVec.reduceBEq, if_true, if_false, Bool.false_eq_true,
        Option.some.injEq] at h ⊢ <;> subst h
    · split
      · exact ⟨_, mem2_2 _ _, byte, ⟨by simp [baseOf, hpc], hA.delay,
          regs_of hA.reg rfl rfl rfl rfl, hA.carry, hA.out, hA.oe⟩⟩
      · exact ⟨a, mem2_1 _ _, byte, ⟨hpc, hA.delay, regs_of hA.reg rfl rfl rfl rfl, hA.carry,
          hA.out, hA.oe⟩⟩
    · exact ⟨_, List.mem_singleton_self _, byte, ⟨by simp [baseOf, hpc], hA.delay,
        regs_of hA.reg rfl rfl rfl rfl, trivial, hA.out, hA.oe⟩⟩
    all_goals exact ⟨_, List.mem_singleton_self _, byte, ⟨by simp [baseOf, hpc], hA.delay,
        regs_upd3 hA.reg rfl rfl rfl, hA.carry, hA.out, hA.oe⟩⟩
  · -- CODEC
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨h1, h2, h3, h4, h5⟩ := stepIn_codec (rom := rom) (s := s) (i := i) hsd
      (by rw [hsi]; exact hop)
    rw [hsi] at h5
    refine ⟨_, List.mem_singleton_self _, byte, ⟨by rw [h1, hpc], by rw [h2, hd], fun j => ?_,
      trivial, fun j => by rw [h3]; exact hA.out j, fun j => by rw [h4]; exact hA.oe j⟩⟩
    simp only [upd]
    by_cases hj3 : j = 3#2
    · simp [hj3, AVal.Approx]
    · by_cases hjr : j = BitVec.extractLsb' 10 2 inst
      · simp [hjr, AVal.Approx]
      · simp only [beq_iff_eq, hj3, hjr, if_false]
        rw [h5 j hjr hj3]; exact hA.reg j
  · -- HOST_IO
    generalize hrs : BitVec.extractLsb' 8 2 inst = rs at h
    rcases bv2_cases rs with rfl | rfl | rfl | rfl <;>
      simp only [BitVec.reduceBEq, if_true, if_false, Bool.false_eq_true] at h
    · exact dflt h
    · -- HOST_RX: byte or empty
      simp only [Option.some.injEq] at h; subst h
      rw [stepIn_hostrx hsd (by rw [hsi]; exact hop) (by rw [hsi]; exact hrs), hsi]
      generalize BitVec.extractLsb' 10 2 inst = rd
      have hfa := approx_forget i.hostRx hA
      by_cases hvl : i.hostRxVld = 1#1
      · refine ⟨{ a.forget with pc := a.pc + 1#6, reg := upd a.forget.reg rd (.rx 0), carry := .const 1#1 },
          by split <;> simp, i.hostRx, ?_⟩
        exact ⟨by simp [setReg, baseOf, hpc], by
            simp [setReg, baseOf, hsd, hd, AState.forget],
          upd_reg (regs_of hfa.reg rfl rfl rfl rfl) _ _ _ (by simp [AVal.Approx]),
          by simp [setReg, ABit.Approx, hvl], hfa.out, hfa.oe⟩
      · have hv0 : i.hostRxVld = 0#1 := by
          rcases bv1_cases i.hostRxVld with h0 | h0
          · exact h0
          · exact absurd h0 hvl
        have hnv : valid.contains a.pc = false := by
          cases hc : valid.contains a.pc
          · rfl
          · exact absurd (hv hsd (by rw [hpc]; exact hc)) hvl
        refine ⟨{ a with pc := a.pc + 1#6, reg := upd a.reg rd .top, carry := .const 0#1 },
          by simp only [hnv, Bool.false_eq_true, if_false]; exact mem2_2 _ _, byte, ?_⟩
        exact ⟨by simp [setReg, baseOf, hpc], by simp [setReg, baseOf, hsd, hd],
          upd_reg (regs_of hA.reg rfl rfl rfl rfl) _ _ _ trivial,
          by simp [setReg, ABit.Approx, hv0], hA.out, hA.oe⟩
    · exact dflt h
    · -- HOST_IO sub 3: pins and enables from a register
      simp only [Option.some.injEq] at h; subst h
      rw [stepIn_hostout hsd (by rw [hsi]; exact hop) (by rw [hsi]; exact hrs), hsi]
      generalize BitVec.extractLsb' 10 2 inst = rd
      refine ⟨_, List.mem_singleton_self _, byte, ⟨by simp [baseOf, hpc], by simp [baseOf, hsd, hd],
        regs_of hA.reg rfl rfl rfl rfl, hA.carry,
        fun j => nibA_sound (hA.reg rd) 0 j, fun j => nibA_sound (hA.reg rd) 4 j⟩⟩

/-! ## Pins change only on a pin write -/

/-- **Pins hold unless a pin write issues.** If the lane does not issue `SETPIN`, `SETOE`,
    `OUTBIT` or `HOST_IO` sub 3 this cycle (it is stalled, or issues anything else), `outPin` and
    `outOe` are unchanged, whatever the inputs. -/
theorem pins_hold (rom : BitVec 6 → BitVec 16) (s : LaneState) (i : LaneIn)
    (h : ¬ (s.delay = 0#8 ∧ isWrite (rom s.pc) = true)) :
    (stepIn rom s i).outPin = s.outPin ∧ (stepIn rom s i).outOe = s.outOe := by
  by_cases hd : s.delay = 0#8
  · have hw : isWrite (rom s.pc) = false := by simpa [hd] using h
    have hd' : (s.delay != 0#8) = false := by simp [hd]
    unfold stepIn
    generalize rom s.pc = inst at hw ⊢
    unfold isWrite at hw
    simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd']
    rcases bv4_cases (BitVec.extractLsb' 12 4 inst) with hop | hop | hop | hop | hop | hop | hop |
      hop | hop | hop | hop | hop | hop | hop | hop | hop <;>
    simp only [hop, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT,
      Op.WAITPIN, Op.JMP, Op.DJNZ, Op.WAITR, Op.EVTOUT, Op.WAITEVT, Op.CODEC, Op.HOST_IO,
      BitVec.reduceBEq, Bool.false_eq_true, if_false, if_true, Bool.or_false, Bool.false_or,
      Bool.true_and, Bool.or_true, Bool.false_and] at hw ⊢
    all_goals first
      | exact ⟨trivial, trivial⟩
      | exact ⟨rfl, rfl⟩
      | ((repeat' split) <;> exact ⟨rfl, rfl⟩)
      | (generalize BitVec.extractLsb' 8 2 inst = rs at hw ⊢
         rcases bv2_cases rs with rfl | rfl | rfl | rfl <;> simp at hw <;>
           simp only [BitVec.reduceBEq, if_true, if_false, Bool.false_eq_true] <;>
           first | exact ⟨trivial, trivial⟩ | exact ⟨rfl, rfl⟩)
  · unfold stepIn stepLane
    simp [hd]

/-! ## The monitor -/

/-- Segment tag (address of the last stop instruction issued, `none` before the first), cycles
    since it issued (`c`), cycles since the last stop or pin-write issue (`g`). -/
structure Mon where
  tag : Option (BitVec 6)
  c   : Nat
  g   : Nat
  deriving Repr, DecidableEq

/-- The monitor after one cycle in which the lane is at `pc` with pending `delay`. -/
def monNext (rom : BitVec 6 → BitVec 16) (sp : Spec) (pc : BitVec 6) (delay : BitVec 8)
    (m : Mon) : Mon :=
  if delay == 0#8 && isStop rom sp pc then ⟨some pc, 1, 1⟩
  else if delay == 0#8 && isWrite (rom pc) then ⟨m.tag, m.c + 1, 1⟩
  else ⟨m.tag, m.c + 1, m.g + 1⟩

/-- The monitor along a concrete run (a function of the run's `pc` and `delay` only). -/
def monRun (rom : BitVec 6 → BitVec 16) (sp : Spec) (inp : Nat → LaneIn) (s : LaneState)
    (m0 : Mon) : Nat → Mon
  | 0 => m0
  | n + 1 => monNext rom sp (runF rom inp s n).pc (runF rom inp s n).delay (monRun rom sp inp s m0 n)

/-! ## Certificates -/

/-- One node: an abstract state, the segment it belongs to, the segment offsets `[lo, hi]` and
    the gaps `[glo, ghi]` at which the lane can be in it, and candidate successor nodes.

    A node with `run = r > 0` stands for the `r + 1` consecutive cycles of a pending delay
    (`Node.at n k`, `k ≤ r`: `delay - k`, intervals shifted by `k`), so a long `NOP` or `WAITR`
    costs one node instead of one per cycle; it needs `r < delay`, so no instruction issues inside
    the run. The compiled checker uses `run = 0` throughout; `SchedKernel` certificates use runs. -/
structure Node where
  st   : AState
  tag  : Option (BitVec 6)
  lo   : Nat
  hi   : Nat
  glo  : Nat
  ghi  : Nat
  succ : List Nat
  run  : Nat := 0

/-- The node's tag and intervals describe the monitor. -/
def Node.Holds (n : Node) (m : Mon) : Prop :=
  n.tag = m.tag ∧ n.lo ≤ m.c ∧ m.c ≤ n.hi ∧ n.glo ≤ m.g ∧ m.g ≤ n.ghi

/-- Cycle `k` of a node's run: `k` fewer delay cycles pending, intervals `k` later. -/
def Node.at (n : Node) (k : Nat) : Node :=
  { n with st := { n.st with delay := n.st.delay - BitVec.ofNat 8 k },
           lo := n.lo + k, hi := n.hi + k, glo := n.glo + k, ghi := n.ghi + k, run := 0 }

theorem Node.at_zero_st (n : Node) : (n.at 0).st = n.st := by
  simp [Node.at]

theorem Node.at_zero_holds {n : Node} {m : Mon} : (n.at 0).Holds m ↔ n.Holds m := by
  simp [Node.at, Node.Holds]

theorem Node.at_pc (n : Node) (k : Nat) : (n.at k).st.pc = n.st.pc := rfl

/-- A run is well formed: no instruction issues inside it. -/
def Node.runOk (n : Node) : Bool := n.run == 0 || decide (n.run < n.st.delay.toNat)

theorem Node.delay_at_ne {n : Node} (h : n.runOk = true) {k : Nat} (hk : k ≤ n.run)
    (hr : 0 < n.run) : (n.at k).st.delay ≠ 0#8 := by
  simp only [Node.runOk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hlt : n.run < n.st.delay.toNat := by omega
  have hd := n.st.delay.isLt
  simp only [Node.at]
  intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 8 by omega)] at this
  omega

theorem Node.at_succ_st (n : Node) (k : Nat) :
    { (n.at k).st with delay := (n.at k).st.delay - 1#8 } = (n.at (k + 1)).st := by
  simp only [Node.at, AState.mk.injEq, and_true, true_and]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega


/-- The intervals of `n'` contain those of `n` advanced by one cycle, as `monNext` does. -/
def edgeOk (rom : BitVec 6 → BitVec 16) (sp : Spec) (n n' : Node) : Bool :=
  if n.st.delay == 0#8 && isStop rom sp n.st.pc then
    n'.tag == some n.st.pc && n'.lo ≤ 1 && 1 ≤ n'.hi && n'.glo ≤ 1 && 1 ≤ n'.ghi
  else if n.st.delay == 0#8 && isWrite (rom n.st.pc) then
    n'.tag == n.tag && n'.lo ≤ n.lo + 1 && n.hi + 1 ≤ n'.hi && n'.glo ≤ 1 && 1 ≤ n'.ghi
  else
    n'.tag == n.tag && n'.lo ≤ n.lo + 1 && n.hi + 1 ≤ n'.hi && n'.glo ≤ n.glo + 1 &&
      n.ghi + 1 ≤ n'.ghi

theorem edgeOk_sound {rom : BitVec 6 → BitVec 16} {sp : Spec} {n n' : Node} {m : Mon}
    (h : edgeOk rom sp n n' = true) (hm : n.Holds m) :
    n'.Holds (monNext rom sp n.st.pc n.st.delay m) := by
  obtain ⟨ht, h1, h2, h3, h4⟩ := hm
  unfold edgeOk at h
  unfold monNext Node.Holds
  by_cases hs : (n.st.delay == 0#8 && isStop rom sp n.st.pc) = true
  · simp only [hs, if_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨e, a1⟩, a2⟩, a3⟩, a4⟩ := h
    exact ⟨e, a1, a2, a3, a4⟩
  · simp only [hs, Bool.false_eq_true, if_false] at h ⊢
    by_cases hw : (n.st.delay == 0#8 && isWrite (rom n.st.pc)) = true
    · simp only [hw, if_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
      obtain ⟨⟨⟨⟨e, a1⟩, a2⟩, a3⟩, a4⟩ := h
      exact ⟨e.trans ht, by omega, by omega, a3, a4⟩
    · simp only [hw, Bool.false_eq_true, if_false, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h ⊢
      obtain ⟨⟨⟨⟨e, a1⟩, a2⟩, a3⟩, a4⟩ := h
      exact ⟨e.trans ht, by omega, by omega, by omega, by omega⟩


/-- Node `n` is closed: its run is well formed, and every abstract successor of the run's last
    cycle is covered by a listed successor node (looked up with `get`), with intervals and tag
    stepped. -/
def nodeOkG (rom : BitVec 6 → BitVec 16) (sp : Spec) (get : Nat → Option Node) (n : Node) : Bool :=
  n.runOk &&
  let e := n.at n.run
  match asucc rom sp.valid e.st with
  | none => false
  | some l => l.all fun a' => n.succ.any fun j =>
      match get j with
      | some n' => ALe a' n'.st && edgeOk rom sp e n'
      | none => false

/-- `nodeOkG` with the successors looked up in an array. -/
def nodeOk (rom : BitVec 6 → BitVec 16) (sp : Spec) (cert : Array Node) (n : Node) : Bool :=
  nodeOkG rom sp (fun j => cert[j]?) n

/-- **The certificate checker.** Every node is closed. -/
def checkCert (rom : BitVec 6 → BitVec 16) (sp : Spec) (cert : Array Node) : Bool :=
  cert.toList.all (nodeOk rom sp cert)

/-- A closed certificate, in any representation: a node list `nodes`, every node closed for the
    successor lookup `get`, and `get` only returns nodes of the list. `checkCert` establishes it for
    an array (`checkCert_ok`); `Plumb.Timing.SchedKernel` for a chunked list the kernel can index
    quickly. -/
def CertOk (rom : BitVec 6 → BitVec 16) (sp : Spec) (get : Nat → Option Node) (nodes : List Node) :
    Prop :=
  nodes.all (nodeOkG rom sp get) = true ∧ ∀ j n', get j = some n' → n' ∈ nodes

theorem checkCert_ok {rom : BitVec 6 → BitVec 16} {sp : Spec} {cert : Array Node}
    (h : checkCert rom sp cert = true) : CertOk rom sp (fun j => cert[j]?) cert.toList :=
  ⟨h, fun _ _ hj => Array.mem_toList_iff.mpr (Array.mem_of_getElem? hj)⟩

/-- The FIFO assumption: whenever the lane issues the instruction at an address in `sp.valid`
    (a `HOST_RX`), the FIFO holds a byte. Vacuous for `sp.valid = []`. -/
def ValidAssum (rom : BitVec 6 → BitVec 16) (sp : Spec) (inp : Nat → LaneIn) (s : LaneState) :
    Prop :=
  ∀ τ, (runF rom inp s τ).delay = 0#8 → sp.valid.contains (runF rom inp s τ).pc = true →
    (inp τ).hostRxVld = 1#1

/-- Node `n` describes lane state `s` and monitor `m`: on some cycle `k` of its run. -/
def Node.Desc (n : Node) (s : LaneState) (m : Mon) : Prop :=
  ∃ k ≤ n.run, (∃ b, Approx b (n.at k).st s) ∧ (n.at k).Holds m

theorem Node.desc_of {n : Node} {s : LaneState} {m : Mon} {b : BitVec 8} (hA : Approx b n.st s)
    (hm : n.Holds m) : n.Desc s m :=
  ⟨0, Nat.zero_le _, ⟨b, by rw [Node.at_zero_st]; exact hA⟩, Node.at_zero_holds.mpr hm⟩

/-- **Certificate soundness, for every program.** If the certificate is closed (`CertOk`) and the
    start state `s` is described by node `n0` whose intervals and tag describe the start monitor
    `m0`, then on **every** cycle `τ`, for every input sequence satisfying `ValidAssum`, some node
    describes the lane state `runF rom inp s τ` and the monitor `monRun … τ`. -/
theorem cert_soundG {rom : BitVec 6 → BitVec 16} {sp : Spec} {get : Nat → Option Node}
    {nodes : List Node} (hc : CertOk rom sp get nodes) {n0 : Node} (hn0 : n0 ∈ nodes)
    {s : LaneState} {byte : BitVec 8} (hA0 : Approx byte n0.st s) {m0 : Mon} (hm0 : n0.Holds m0)
    {inp : Nat → LaneIn} (hv : ValidAssum rom sp inp s) :
    ∀ τ, ∃ n ∈ nodes, n.Desc (runF rom inp s τ) (monRun rom sp inp s m0 τ) := by
  intro τ
  induction τ with
  | zero => exact ⟨n0, hn0, Node.desc_of hA0 hm0⟩
  | succ τ ih =>
    obtain ⟨n, hn, k, hk, ⟨b, hA⟩, hm⟩ := ih
    have hok : nodeOkG rom sp get n = true := List.all_eq_true.mp hc.1 n hn
    unfold nodeOkG at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hrun, hok⟩ := hok
    rcases Nat.lt_or_ge k n.run with hlt | hge
    · -- inside the run: one more delay cycle, same node
      have hne : (n.at k).st.delay ≠ 0#8 := Node.delay_at_ne hrun hk (by omega)
      have hl : asucc rom sp.valid (n.at k).st =
          some [{ (n.at k).st with delay := (n.at k).st.delay - 1#8 }] := by
        unfold asucc astep
        simp [hne]
      obtain ⟨a', ha', b', hA'⟩ := asucc_sound (i := inp τ) hl hA (fun hd hc' => hv τ hd hc')
      rw [List.mem_singleton] at ha'
      subst ha'
      refine ⟨n, hn, k + 1, hlt, ⟨b', ?_⟩, ?_⟩
      · rw [runF_succ', ← Node.at_succ_st]; exact hA'
      · have hd : (runF rom inp s τ).delay ≠ 0#8 := by rw [hA.delay]; exact hne
        obtain ⟨ht, h1, h2, h3, h4⟩ := hm
        simp only [monRun, monNext]
        have : ((runF rom inp s τ).delay == 0#8) = false := by simpa using hd
        simp only [this, Bool.false_and, Bool.false_eq_true, if_false]
        simp only [Node.at, Node.Holds] at ht h1 h2 h3 h4 ⊢
        exact ⟨ht, by omega, by omega, by omega, by omega⟩
    · -- the run's last cycle: step through the certificate edges
      have hkr : k = n.run := by omega
      subst hkr
      split at hok
      · simp at hok
      rename_i l hl
      obtain ⟨a', ha', b', hA'⟩ := asucc_sound (i := inp τ) hl hA (fun hd hc' => hv τ hd hc')
      have hany := List.all_eq_true.mp hok a' ha'
      obtain ⟨j, -, hj⟩ := List.any_eq_true.mp hany
      split at hj
      · rename_i n' hn'
        simp only [Bool.and_eq_true] at hj
        refine ⟨n', hc.2 j n' hn', Node.desc_of (b := b') ?_ ?_⟩
        · rw [runF_succ']; exact approx_mono hj.1 hA'
        · have he := edgeOk_sound hj.2 hm
          simp only [monRun]
          rw [hA.pc, hA.delay]
          exact he
      · simp at hj

/-- The array version (`run = 0` or not). -/
theorem cert_sound {rom : BitVec 6 → BitVec 16} {sp : Spec} {cert : Array Node}
    (hc : checkCert rom sp cert = true) {n0 : Node} (hn0 : n0 ∈ cert.toList)
    {s : LaneState} {byte : BitVec 8} (hA0 : Approx byte n0.st s) {m0 : Mon} (hm0 : n0.Holds m0)
    {inp : Nat → LaneIn} (hv : ValidAssum rom sp inp s) :
    ∀ τ, ∃ n ∈ cert.toList, n.Desc (runF rom inp s τ) (monRun rom sp inp s m0 τ) :=
  cert_soundG (checkCert_ok hc) hn0 hA0 hm0 hv

/-- The largest segment offset any node allows. -/
def maxHiL (nodes : List Node) : Nat := nodes.foldl (fun m n => max m (n.hi + n.run)) 0

/-- `maxHiL` of an array. -/
def maxHi (cert : Array Node) : Nat := maxHiL cert.toList

theorem le_foldl_max (l : List Node) (m0 : Nat) :
    m0 ≤ l.foldl (fun m n => max m (n.hi + n.run)) m0 := by
  induction l generalizing m0 with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem hi_le_maxHiL {l : List Node} {n : Node} (hn : n ∈ l) : n.hi + n.run ≤ maxHiL l := by
  unfold maxHiL
  induction l with
  | nil => simp at hn
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hn with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) (le_foldl_max _ _)
    · have := ih h
      exact Nat.le_trans this (by
        clear ih this h
        generalize xs = ys
        have key : ∀ (ys : List Node) (a b : Nat), a ≤ b →
            ys.foldl (fun m n => max m (n.hi + n.run)) a ≤
              ys.foldl (fun m n => max m (n.hi + n.run)) b := by
          intro ys
          induction ys with
          | nil => intro a b h; exact h
          | cons y ys ihy =>
            intro a b h
            exact ihy _ _ (by show max a (y.hi + y.run) ≤ max b (y.hi + y.run); omega)
        exact key ys 0 _ (Nat.zero_le _))

theorem hi_le_maxHi {cert : Array Node} {n : Node} (hn : n ∈ cert.toList) :
    n.hi + n.run ≤ maxHi cert :=
  hi_le_maxHiL hn

/-- **No unbounded loop between waits.** Under `cert_soundG`'s hypotheses the segment offset
    never exceeds `maxHiL nodes`: the lane issues a stop instruction (a wait, a `HOST_RX`, a halt, a
    listed head) at least once every `maxHiL nodes` cycles, on every input. -/
theorem clock_boundedG {rom : BitVec 6 → BitVec 16} {sp : Spec} {get : Nat → Option Node}
    {nodes : List Node} (hc : CertOk rom sp get nodes) {n0 : Node} (hn0 : n0 ∈ nodes)
    {s : LaneState} {byte : BitVec 8} (hA0 : Approx byte n0.st s) {m0 : Mon} (hm0 : n0.Holds m0)
    {inp : Nat → LaneIn} (hv : ValidAssum rom sp inp s) (τ : Nat) :
    (monRun rom sp inp s m0 τ).c ≤ maxHiL nodes := by
  obtain ⟨n, hn, k, hk, -, hm⟩ := cert_soundG hc hn0 hA0 hm0 hv τ
  have := hi_le_maxHiL hn
  have h2 := hm.2.2.1
  simp only [Node.at] at h2
  omega

theorem clock_bounded {rom : BitVec 6 → BitVec 16} {sp : Spec} {cert : Array Node}
    (hc : checkCert rom sp cert = true) {n0 : Node} (hn0 : n0 ∈ cert.toList)
    {s : LaneState} {byte : BitVec 8} (hA0 : Approx byte n0.st s) {m0 : Mon} (hm0 : n0.Holds m0)
    {inp : Nat → LaneIn} (hv : ValidAssum rom sp inp s) (τ : Nat) :
    (monRun rom sp inp s m0 τ).c ≤ maxHi cert :=
  clock_boundedG (checkCert_ok hc) hn0 hA0 hm0 hv τ

/-- A node describing a state with no pending delay is at the start of its run, so the node
    itself describes it. -/
theorem Node.desc_delay0 {n : Node} (hr : n.runOk = true) {s : LaneState} {m : Mon}
    (hd : n.Desc s m) (h0 : s.delay = 0#8) :
    n.st.pc = s.pc ∧ n.st.delay = 0#8 ∧ n.Holds m := by
  obtain ⟨k, hk, ⟨b, hA⟩, hm⟩ := hd
  have hz : (n.at k).st.delay = 0#8 := hA.delay.symm.trans h0
  have hk0 : k = 0 := by
    rcases Nat.eq_zero_or_pos n.run with h | h
    · omega
    · exact absurd hz (Node.delay_at_ne hr hk h)
  subst hk0
  rw [Node.at_zero_st] at hA hz
  exact ⟨hA.pc.symm, hz, Node.at_zero_holds.mp hm⟩

/-- **The edge schedule, for every program.** Under `cert_soundG`'s hypotheses: if the lane's
    output pins or output enables change between cycle `τ` and `τ + 1`, then at `τ` the lane issued
    a pin write (`SETPIN` / `SETOE` / `OUTBIT` / `HOST_IO` sub 3) at its `pc`, and some node at that
    address with no pending delay has the segment's tag, an interval `[lo, hi]` containing the
    write's segment offset `c` and an interval `[glo, ghi]` containing the gap `g` since the
    previous write (or the segment start). Every edge the lane drives is emitted at a scheduled
    offset; when `lo = hi` that offset is exact. -/
theorem sched_edgeG {rom : BitVec 6 → BitVec 16} {sp : Spec} {get : Nat → Option Node}
    {nodes : List Node} (hc : CertOk rom sp get nodes) {n0 : Node} (hn0 : n0 ∈ nodes)
    {s : LaneState} {byte : BitVec 8} (hA0 : Approx byte n0.st s) {m0 : Mon} (hm0 : n0.Holds m0)
    {inp : Nat → LaneIn} (hv : ValidAssum rom sp inp s) (τ : Nat)
    (hch : (runF rom inp s (τ + 1)).outPin ≠ (runF rom inp s τ).outPin ∨
      (runF rom inp s (τ + 1)).outOe ≠ (runF rom inp s τ).outOe) :
    (runF rom inp s τ).delay = 0#8 ∧ isWrite (rom (runF rom inp s τ).pc) = true ∧
    ∃ n ∈ nodes, n.st.pc = (runF rom inp s τ).pc ∧ n.st.delay = 0#8 ∧
      n.Holds (monRun rom sp inp s m0 τ) := by
  have hw : (runF rom inp s τ).delay = 0#8 ∧ isWrite (rom (runF rom inp s τ).pc) = true := by
    refine Classical.byContradiction fun hn => ?_
    have := pins_hold rom (runF rom inp s τ) (inp τ) hn
    rw [← runF_succ'] at this
    rcases hch with h | h
    · exact h this.1
    · exact h this.2
  obtain ⟨n, hn, hd⟩ := cert_soundG hc hn0 hA0 hm0 hv τ
  have hr : n.runOk = true := by
    have := List.all_eq_true.mp hc.1 n hn
    unfold nodeOkG at this
    simp only [Bool.and_eq_true] at this
    exact this.1
  exact ⟨hw.1, hw.2, n, hn, Node.desc_delay0 hr hd hw.1⟩

theorem sched_edge {rom : BitVec 6 → BitVec 16} {sp : Spec} {cert : Array Node}
    (hc : checkCert rom sp cert = true) {n0 : Node} (hn0 : n0 ∈ cert.toList)
    {s : LaneState} {byte : BitVec 8} (hA0 : Approx byte n0.st s) {m0 : Mon} (hm0 : n0.Holds m0)
    {inp : Nat → LaneIn} (hv : ValidAssum rom sp inp s) (τ : Nat)
    (hch : (runF rom inp s (τ + 1)).outPin ≠ (runF rom inp s τ).outPin ∨
      (runF rom inp s (τ + 1)).outOe ≠ (runF rom inp s τ).outOe) :
    (runF rom inp s τ).delay = 0#8 ∧ isWrite (rom (runF rom inp s τ).pc) = true ∧
    ∃ n ∈ cert.toList, n.st.pc = (runF rom inp s τ).pc ∧ n.st.delay = 0#8 ∧
      n.Holds (monRun rom sp inp s m0 τ) :=
  sched_edgeG (checkCert_ok hc) hn0 hA0 hm0 hv τ hch

/-! ## From reset -/

/-- The lane's reset state (all zero) as an abstract state. -/
def resetA : AState :=
  { pc := 0#6, delay := 0#8, reg := fun _ => .const 0#8, carry := .const 0#1,
    out := fun _ => .const 0#1, oe := fun _ => .const 0#1 }

theorem approx_reset (byte : BitVec 8) : Approx byte resetA ({} : LaneState) := by
  refine ⟨rfl, rfl, fun j => ?_, rfl, fun j => ?_, fun j => ?_⟩ <;>
    rcases bv2_cases j with rfl | rfl | rfl | rfl <;> rfl

/-- The start monitor: no segment yet, clocks at 0. -/
def mon0 : Mon := ⟨none, 0, 0⟩

/-- Node `n0` describes the reset state with the start monitor. -/
def startOk (n0 : Node) : Bool :=
  ALe resetA n0.st && n0.tag == none && n0.lo == 0 && n0.glo == 0

theorem startOk_sound {n0 : Node} (h : startOk n0 = true) :
    Approx 0#8 n0.st ({} : LaneState) ∧ n0.Holds mon0 := by
  simp only [startOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hle, ht⟩, hlo⟩, hglo⟩ := h
  exact ⟨approx_mono hle (approx_reset 0#8), ⟨ht, by simp [mon0, hlo], by simp [mon0],
    by simp [mon0, hglo], by simp [mon0]⟩⟩

/-- A certificate for a program started from reset, in any representation: closed, with a node
    describing the reset state and the start monitor. -/
def ProgramOk (rom : BitVec 6 → BitVec 16) (sp : Spec) (get : Nat → Option Node)
    (nodes : List Node) : Prop :=
  CertOk rom sp get nodes ∧ ∃ n0 ∈ nodes, Approx 0#8 n0.st ({} : LaneState) ∧ n0.Holds mon0

/-- A certificate for a program started from reset: closed, and node 0 is the reset state with
    the start monitor. -/
def checkProgram (rom : BitVec 6 → BitVec 16) (sp : Spec) (cert : Array Node) : Bool :=
  checkCert rom sp cert &&
    match cert[0]? with
    | some n0 => startOk n0
    | none => false

theorem checkProgram_ok {rom : BitVec 6 → BitVec 16} {sp : Spec} {cert : Array Node}
    (h : checkProgram rom sp cert = true) : ProgramOk rom sp (fun j => cert[j]?) cert.toList := by
  unfold checkProgram at h
  simp only [Bool.and_eq_true] at h
  refine ⟨checkCert_ok h.1, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i n0 hn0
    exact ⟨n0, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn0), startOk_sound h2⟩
  · simp at h2

theorem checkProgram_start {rom : BitVec 6 → BitVec 16} {sp : Spec} {cert : Array Node}
    (h : checkProgram rom sp cert = true) :
    checkCert rom sp cert = true ∧ ∃ n0 ∈ cert.toList, Approx 0#8 n0.st ({} : LaneState) ∧
      n0.Holds mon0 :=
  ⟨by unfold checkProgram at h; simp only [Bool.and_eq_true] at h; exact h.1,
   (checkProgram_ok h).2⟩

/-- **From reset, any certificate representation.** If `ProgramOk rom sp get nodes`, a lane
    running `rom` from its reset state satisfies `cert_soundG`, `sched_edgeG` and `clock_boundedG`
    from cycle 0, with the start monitor `mon0`. -/
theorem cert_from_resetG {rom : BitVec 6 → BitVec 16} {sp : Spec} {get : Nat → Option Node}
    {nodes : List Node} (h : ProgramOk rom sp get nodes) {inp : Nat → LaneIn}
    (hv : ValidAssum rom sp inp ({} : LaneState)) :
    (∀ τ, ∃ n ∈ nodes, n.Desc (runF rom inp {} τ) (monRun rom sp inp {} mon0 τ)) ∧
    (∀ τ, (runF rom inp {} (τ + 1)).outPin ≠ (runF rom inp {} τ).outPin ∨
      (runF rom inp {} (τ + 1)).outOe ≠ (runF rom inp {} τ).outOe →
      (runF rom inp {} τ).delay = 0#8 ∧ isWrite (rom (runF rom inp {} τ).pc) = true ∧
      ∃ n ∈ nodes, n.st.pc = (runF rom inp {} τ).pc ∧ n.st.delay = 0#8 ∧
        n.Holds (monRun rom sp inp {} mon0 τ)) ∧
    (∀ τ, (monRun rom sp inp {} mon0 τ).c ≤ maxHiL nodes) := by
  obtain ⟨hc, n0, hn0, hA0, hm0⟩ := h
  exact ⟨cert_soundG hc hn0 hA0 hm0 hv, fun τ hch => sched_edgeG hc hn0 hA0 hm0 hv τ hch,
    clock_boundedG hc hn0 hA0 hm0 hv⟩

/-- **From reset.** If `checkProgram rom sp cert = true`, a lane running `rom` from its reset state
    satisfies `cert_sound` and `sched_edge` from cycle 0, with the start monitor `mon0`. -/
theorem cert_from_reset {rom : BitVec 6 → BitVec 16} {sp : Spec} {cert : Array Node}
    (h : checkProgram rom sp cert = true) {inp : Nat → LaneIn}
    (hv : ValidAssum rom sp inp ({} : LaneState)) :
    (∀ τ, ∃ n ∈ cert.toList, n.Desc (runF rom inp {} τ) (monRun rom sp inp {} mon0 τ)) ∧
    (∀ τ, (runF rom inp {} (τ + 1)).outPin ≠ (runF rom inp {} τ).outPin ∨
      (runF rom inp {} (τ + 1)).outOe ≠ (runF rom inp {} τ).outOe →
      (runF rom inp {} τ).delay = 0#8 ∧ isWrite (rom (runF rom inp {} τ).pc) = true ∧
      ∃ n ∈ cert.toList, n.st.pc = (runF rom inp {} τ).pc ∧ n.st.delay = 0#8 ∧
        n.Holds (monRun rom sp inp {} mon0 τ)) ∧
    (∀ τ, (monRun rom sp inp {} mon0 τ).c ≤ maxHi cert) :=
  cert_from_resetG (checkProgram_ok h) hv

end Plumb.Timing
