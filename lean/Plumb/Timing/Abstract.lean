import Plumb.Firmware.Run

/-!
# Abstract interpreter for one lane (`Plumb.Timing.Abstract`)

The timing checker runs a lane program on an *abstract* state: the program counter and the
`delay` counter are exact, and the registers, carry, output pins and output enables are either a
known constant, a symbolic piece of the byte read by the triggering `HOST_RX` (`rx k` stands for
`byte >>> k`), or unknown (`top`). Input pins, the event bus and the host FIFO are never known.

Because the ISA has no data-dependent timing except `WAITPIN` / `WAITEVT`, a run that does not
branch on an unknown value has the same schedule for every input. `astep` refuses (`none`) any
step whose control depends on an unknown, and any instruction it does not model (`ALU`, `ADDI`,
`WAITEVT`, `CODEC`, `HOST_IO` sub 3). `seg` runs `astep` cycle by cycle until the lane is about to
issue a stop instruction (the loop head or a `WAITPIN`), and returns the abstract state of every
cycle.

`seg_sound` is the one simulation theorem: for **every** program, every concrete state the
starting abstract state describes, and every input sequence, the abstract state at cycle `τ` of
the trace describes the concrete lane state `runF rom inp s τ`. The first instruction may be a
wait (`WAITPIN`) or a host read (`HOST_RX`); its outcome is an assumption of the theorem
(`FirstOk`), which is how a segment starts at the release of a wait.
-/

namespace Plumb.Timing

open Plumb.Spec Plumb.Firmware

/-! ## Abstract values -/

/-- An abstract bit: a constant, bit `k` of the triggering host byte, or unknown. -/
inductive ABit where
  | const (b : BitVec 1)
  | rxBit (k : Nat)
  | top
  deriving DecidableEq, Repr

/-- An abstract register: a constant, the triggering host byte shifted right by `k`, or unknown. -/
inductive AVal where
  | const (v : BitVec 8)
  | rx (k : Nat)
  | top
  deriving DecidableEq, Repr

/-- What an abstract bit says about a concrete bit, given the triggering host byte. -/
def ABit.Approx (byte : BitVec 8) : ABit → BitVec 1 → Prop
  | .const b, x => x = b
  | .rxBit k, x => x = BitVec.extractLsb' k 1 byte
  | .top, _ => True

/-- What an abstract register says about a concrete register. -/
def AVal.Approx (byte : BitVec 8) : AVal → BitVec 8 → Prop
  | .const v, x => x = v
  | .rx k, x => x = byte >>> k
  | .top, _ => True

def AVal.known : AVal → Option (BitVec 8)
  | .const v => some v
  | _ => none

def ABit.known : ABit → Option (BitVec 1)
  | .const b => some b
  | _ => none

/-- Bit 0 of a register (what `OUTBIT` with `msb = 0` drives). -/
def AVal.lsb : AVal → ABit
  | .const v => .const (BitVec.extractLsb' 0 1 v)
  | .rx k => .rxBit k
  | .top => .top

/-- Logical right shift by one (what `OUTBIT` with `msb = 0` leaves in the register). -/
def AVal.shr : AVal → AVal
  | .const v => .const (0#1 ++ BitVec.extractLsb' 1 7 v)
  | .rx k => .rx (k + 1)
  | .top => .top

/-- Bit 7 of a register (what `OUTBIT` with `msb = 1` drives). -/
def AVal.msb : AVal → ABit
  | .const v => .const (BitVec.extractLsb' 7 1 v)
  | _ => .top

/-- Left shift by one (what `OUTBIT` with `msb = 1` leaves in the register). -/
def AVal.shl : AVal → AVal
  | .const v => .const (BitVec.extractLsb' 0 7 v ++ 0#1)
  | _ => .top

/-- Abstract lane state. `pc` and `delay` are exact. -/
structure AState where
  pc    : BitVec 6
  delay : BitVec 8
  reg   : BitVec 2 → AVal
  carry : ABit
  out   : BitVec 2 → ABit
  oe    : BitVec 2 → ABit

/-- Point update of a 4-entry table. -/
def upd {α : Type} (f : BitVec 2 → α) (i : BitVec 2) (x : α) : BitVec 2 → α :=
  fun j => if j == i then x else f j

/-- `SETPIN` / `SETOE`: bits selected by `mask` become the matching bit of `val`. -/
def maskSet (f : BitVec 2 → ABit) (mask val : BitVec 4) : BitVec 2 → ABit :=
  fun j => if getBit4 mask j == 1#1 then ABit.const (getBit4 val j) else f j

/-- `a` describes the concrete lane state `s` (given the triggering host byte `byte`). Fields
    the abstraction does not track (`evtOut`, `prevInPin`, `hostTx`, `hostTxVld`) are free. -/
structure Approx (byte : BitVec 8) (a : AState) (s : LaneState) : Prop where
  pc    : s.pc = a.pc
  delay : s.delay = a.delay
  reg   : ∀ i, (a.reg i).Approx byte (getReg s i)
  carry : a.carry.Approx byte s.carry
  out   : ∀ i, (a.out i).Approx byte (getBit4 s.outPin i)
  oe    : ∀ i, (a.oe i).Approx byte (getBit4 s.outOe i)

/-! ## Instruction fields and the wait condition -/

def opOf (inst : BitVec 16) : BitVec 4 := BitVec.extractLsb' 12 4 inst
def rdOf (inst : BitVec 16) : BitVec 2 := BitVec.extractLsb' 10 2 inst
def rsOf (inst : BitVec 16) : BitVec 2 := BitVec.extractLsb' 8 2 inst
def immOf (inst : BitVec 16) : BitVec 8 := BitVec.extractLsb' 0 8 inst

/-- The `WAITPIN` condition exactly as `stepLane` computes it. -/
def waitMet (inst : BitVec 16) (prevIn inPin : BitVec 4) : Bool :=
  let rd := BitVec.extractLsb' 10 2 inst
  let rs := BitVec.extractLsb' 8 2 inst
  let cur := getBit4 inPin rs
  let prev := getBit4 prevIn rs
  if rd == 0#2 then cur == 0#1
  else if rd == 1#2 then cur == 1#1
  else if rd == 2#2 then (prev == 0#1) && (cur == 1#1)
  else (prev == 1#1) && (cur == 0#1)

/-- Assumption on the first cycle of a segment: if the instruction is a `WAITPIN`, its condition
    holds (the wait releases now); if it is `HOST_RX`, the FIFO is non-empty and its head is
    `byte`. -/
def FirstOk (inst : BitVec 16) (s : LaneState) (i : LaneIn) (byte : BitVec 8) : Prop :=
  (BitVec.extractLsb' 12 4 inst = Op.WAITPIN → waitMet inst s.prevInPin i.inPin = true) ∧
  (BitVec.extractLsb' 12 4 inst = Op.HOST_IO → BitVec.extractLsb' 8 2 inst = 1#2 →
    i.hostRxVld = 1#1 ∧ i.hostRx = byte)

/-! ## One abstract cycle -/

/-- One abstract cycle. `first` marks the first cycle of a segment, where `WAITPIN` releases and
    `HOST_RX` reads `byte` with the valid bit set (see `FirstOk`). `none` means "cannot analyse":
    an unmodelled instruction, a branch or delay on an unknown value, or a wait after the first
    cycle. -/
def astep (rom : BitVec 6 → BitVec 16) (first : Bool) (a : AState) : Option AState :=
  if a.delay != 0#8 then some { a with delay := a.delay - 1#8 }
  else
    let inst := rom a.pc
    let op  := BitVec.extractLsb' 12 4 inst
    let rd  := BitVec.extractLsb' 10 2 inst
    let rs  := BitVec.extractLsb' 8 2 inst
    let imm := BitVec.extractLsb' 0 8 inst
    let pc1 := a.pc + 1#6
    let base : AState := { a with pc := pc1 }
    if op == Op.NOP then some { base with delay := imm }
    else if op == Op.LDI then some { base with reg := upd a.reg rd (.const imm) }
    else if op == Op.SETPIN then
      some { base with out := maskSet a.out (BitVec.extractLsb' 0 4 imm) (BitVec.extractLsb' 4 4 imm) }
    else if op == Op.SETOE then
      some { base with oe := maskSet a.oe (BitVec.extractLsb' 0 4 imm) (BitVec.extractLsb' 4 4 imm) }
    else if op == Op.OUTBIT then
      let msb   := BitVec.extractLsb' 0 1 imm
      let oeSel := BitVec.extractLsb' 1 1 imm
      let v := a.reg rd
      let b  := if msb == 1#1 then v.msb else v.lsb
      let sh := if msb == 1#1 then v.shl else v.shr
      some { base with
        out   := if oeSel == 1#1 then a.out else upd a.out rs b
        oe    := if oeSel == 1#1 then upd a.oe rs b else a.oe
        delay := 0#2 ++ BitVec.extractLsb' 2 6 imm
        carry := b
        reg   := upd a.reg rd sh }
    else if op == Op.INBIT then
      some { base with
        delay := 0#2 ++ BitVec.extractLsb' 2 6 imm
        carry := .top
        reg   := if BitVec.extractLsb' 1 1 imm == 1#1 then a.reg else upd a.reg rd .top }
    else if op == Op.WAITPIN then
      if first then some { base with delay := imm } else none
    else if op == Op.JMP then
      let target := BitVec.extractLsb' 0 6 imm
      let taken : Option Bool :=
        if rd == 0#2 then some true
        else if rd == 1#2 then (a.reg rs).known.map (fun v => v != 0#8)
        else if rd == 2#2 then (a.reg rs).known.map (fun v => v == 0#8)
        else a.carry.known.map (fun c => c == 1#1)
      taken.map (fun t => { base with pc := if t then target else pc1 })
    else if op == Op.DJNZ then
      match (a.reg rd).known with
      | some v =>
        let d := v - 1#8
        some { base with
          reg := upd a.reg rd (.const d)
          pc  := if d != 0#8 then BitVec.extractLsb' 0 6 imm else pc1 }
      | none => none
    else if op == Op.WAITR then
      (a.reg rd).known.map (fun v => { base with delay := v })
    else if op == Op.EVTOUT then some base
    else if op == Op.HOST_IO then
      if rs == 0#2 then some base
      else if rs == 1#2 then
        if first then some { base with reg := upd a.reg rd (.rx 0), carry := .const 1#1 }
        else some { base with reg := upd a.reg rd .top, carry := .top }
      else if rs == 2#2 then some { base with reg := upd a.reg rd .top }
      else none
    else none

/-- Is the lane, in abstract state `a`, about to issue a stop instruction: the loop head `head`
    or any `WAITPIN`? -/
def atStop (rom : BitVec 6 → BitVec 16) (head : BitVec 6) (a : AState) : Bool :=
  a.delay == 0#8 && (a.pc == head || BitVec.extractLsb' 12 4 (rom a.pc) == Op.WAITPIN)

/-- Run abstract cycles from `a` until the lane is about to issue a stop instruction (never on
    the first cycle), returning the abstract state of every cycle, first to last. `none` if a
    cycle cannot be analysed or `fuel` cycles pass. -/
def seg (rom : BitVec 6 → BitVec 16) (head : BitVec 6) :
    Nat → Bool → AState → Option (List AState)
  | 0, _, _ => none
  | fuel + 1, first, a =>
    if !first && atStop rom head a then some [a]
    else match astep rom first a with
      | some a' => (seg rom head fuel false a').map (a :: ·)
      | none => none

/-! ## Lemmas about the concrete lane -/

theorem bv2_cases : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by decide

theorem bv4_cases : ∀ x : BitVec 4,
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  decide

theorem bv1_cases : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide

theorem getReg_setReg (s : LaneState) (rd j : BitVec 2) (v : BitVec 8) :
    getReg (setReg s rd v) j = if j == rd then v else getReg s j := by
  rcases bv2_cases rd with h | h | h | h <;> rcases bv2_cases j with h' | h' | h' | h' <;>
    subst h h' <;> simp [getReg, setReg]

theorem getBit4_setBit4 : ∀ (v : BitVec 4) (b : BitVec 1) (idx j : BitVec 2),
    getBit4 (setBit4 v idx b) j = if j == idx then b else getBit4 v j := by decide

theorem getBit4_mask : ∀ (o m x : BitVec 4) (j : BitVec 2),
    getBit4 ((o &&& ~~~m) ||| (x &&& m)) j = if getBit4 m j == 1#1 then getBit4 x j else getBit4 o j := by
  decide

theorem getBit4_eq (v : BitVec 4) (j : BitVec 2) : getBit4 v j = BitVec.extractLsb' j.toNat 1 v := by
  rcases bv2_cases j with h | h | h | h <;> subst h <;> rfl

theorem lsb_shift (byte : BitVec 8) (k : Nat) :
    BitVec.extractLsb' 0 1 (byte >>> k) = BitVec.extractLsb' k 1 byte := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]

theorem shr_shift (byte : BitVec 8) (k : Nat) :
    0#1 ++ BitVec.extractLsb' 1 7 (byte >>> k) = byte >>> (k + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  by_cases h7 : i < 7
  · simp [h7]; congr 1; omega
  · have : i = 7 := by omega
    subst this
    simp

/-- `runF` one more cycle at the end. -/
theorem runF_succ' (rom : BitVec 6 → BitVec 16) (inp : Nat → LaneIn) (s : LaneState) (n : Nat) :
    runF rom inp s (n + 1) = stepIn rom (runF rom inp s n) (inp n) := by
  rw [runF_add, runF_succ, runF_zero]
  simp


/-! ## Soundness of one abstract cycle -/

theorem upd_reg {byte : BitVec 8} {f : BitVec 2 → AVal} {s : LaneState}
    (hf : ∀ i, (f i).Approx byte (getReg s i)) (rd : BitVec 2) (v : AVal) (x : BitVec 8)
    (hx : v.Approx byte x) : ∀ i, (upd f rd v i).Approx byte (getReg (setReg s rd x) i) := by
  intro i
  rw [getReg_setReg]
  unfold upd
  split <;> simp_all

theorem upd_bit {byte : BitVec 8} {f : BitVec 2 → ABit} {o : BitVec 4}
    (hf : ∀ i, (f i).Approx byte (getBit4 o i)) (rs : BitVec 2) (b : ABit) (x : BitVec 1)
    (hx : b.Approx byte x) : ∀ i, (upd f rs b i).Approx byte (getBit4 (setBit4 o rs x) i) := by
  intro i
  rw [getBit4_setBit4]
  unfold upd
  split <;> simp_all

theorem maskSet_bit {byte : BitVec 8} {f : BitVec 2 → ABit} {o : BitVec 4}
    (hf : ∀ i, (f i).Approx byte (getBit4 o i)) (m x : BitVec 4) :
    ∀ i, (maskSet f m x i).Approx byte (getBit4 ((o &&& ~~~m) ||| (x &&& m)) i) := by
  intro i
  rw [getBit4_mask]
  unfold maskSet
  split <;> simp_all [ABit.Approx]

theorem AVal.known_sound {byte : BitVec 8} {v : AVal} {x w : BitVec 8} (h : v.known = some w)
    (hx : v.Approx byte x) : x = w := by
  cases v <;> simp_all [AVal.known, AVal.Approx]

theorem ABit.known_sound {byte : BitVec 8} {v : ABit} {x w : BitVec 1} (h : v.known = some w)
    (hx : v.Approx byte x) : x = w := by
  cases v <;> simp_all [ABit.known, ABit.Approx]

theorem lsb_sound {byte : BitVec 8} {v : AVal} {x : BitVec 8} (hx : v.Approx byte x) :
    v.lsb.Approx byte (BitVec.extractLsb' 0 1 x) := by
  cases v <;> simp_all [AVal.lsb, AVal.Approx, ABit.Approx, lsb_shift]

theorem shr_sound {byte : BitVec 8} {v : AVal} {x : BitVec 8} (hx : v.Approx byte x) :
    v.shr.Approx byte (0#1 ++ BitVec.extractLsb' 1 7 x) := by
  cases v <;> simp_all [AVal.shr, AVal.Approx, shr_shift]

theorem msb_sound {byte : BitVec 8} {v : AVal} {x : BitVec 8} (hx : v.Approx byte x) :
    v.msb.Approx byte (BitVec.extractLsb' 7 1 x) := by
  cases v <;> simp_all [AVal.msb, AVal.Approx, ABit.Approx]

theorem shl_sound {byte : BitVec 8} {v : AVal} {x : BitVec 8} (hx : v.Approx byte x) :
    v.shl.Approx byte (BitVec.extractLsb' 0 7 x ++ 0#1) := by
  cases v <;> simp_all [AVal.shl, AVal.Approx]

/-- **One abstract cycle is sound**, for every program, state and input. -/
theorem astep_sound {rom : BitVec 6 → BitVec 16} {first : Bool} {a a' : AState} {s : LaneState}
    {i : LaneIn} {byte : BitVec 8} (h : astep rom first a = some a') (hA : Approx byte a s)
    (hf : first = true → FirstOk (rom s.pc) s i byte) :
    Approx byte a' (stepIn rom s i) := by
  obtain ⟨hpc, hdl, hreg, hcy, hout, hoe⟩ := hA
  unfold stepIn
  rw [hpc] at hf ⊢
  by_cases hd : a.delay = 0#8
  · have hsd : s.delay = 0#8 := hdl.trans hd
    simp only [astep, hd, bne_self_eq_false, Bool.false_eq_true, if_false] at h
    simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hsd, bne_self_eq_false]
    generalize rom a.pc = inst at h hf ⊢
    rcases bv4_cases (BitVec.extractLsb' 12 4 inst) with hop | hop | hop | hop | hop | hop | hop |
      hop | hop | hop | hop | hop | hop | hop | hop | hop <;>
    simp only [hop, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT,
      Op.WAITPIN, Op.JMP, Op.DJNZ, Op.WAITR, Op.EVTOUT, Op.WAITEVT, Op.CODEC, Op.HOST_IO,
      BitVec.reduceBEq, Bool.false_eq_true, if_false, if_true, reduceCtorEq] at h hf ⊢
    · -- NOP
      simp only [Option.some.injEq] at h; subst h
      exact ⟨by rw [hpc], rfl, hreg, hcy, hout, hoe⟩
    · -- LDI
      simp only [Option.some.injEq] at h; subst h
      exact ⟨by simp [setReg, hpc], by simp [setReg], upd_reg hreg _ _ _ rfl, hcy, hout, hoe⟩
    · -- SETPIN
      simp only [Option.some.injEq] at h; subst h
      exact ⟨by simp [hpc], rfl, hreg, hcy, maskSet_bit hout _ _, hoe⟩
    · -- SETOE
      simp only [Option.some.injEq] at h; subst h
      exact ⟨by simp [hpc], rfl, hreg, hcy, hout, maskSet_bit hoe _ _⟩
    · -- OUTBIT
      simp only [Option.some.injEq] at h; subst h
      have hr := hreg (BitVec.extractLsb' 10 2 inst)
      by_cases hm : (BitVec.extractLsb' 0 1 (BitVec.extractLsb' 0 8 inst) == 1#1) = true <;>
      by_cases ho : (BitVec.extractLsb' 1 1 (BitVec.extractLsb' 0 8 inst) == 1#1) = true <;>
      simp only [hm, ho, if_true, if_false, Bool.false_eq_true]
      · exact ⟨by simp [setReg, hpc], by simp [setReg], upd_reg hreg _ _ _ (shl_sound hr),
          msb_sound hr, hout, upd_bit hoe _ _ _ (msb_sound hr)⟩
      · exact ⟨by simp [setReg, hpc], by simp [setReg], upd_reg hreg _ _ _ (shl_sound hr),
          msb_sound hr, upd_bit hout _ _ _ (msb_sound hr), hoe⟩
      · exact ⟨by simp [setReg, hpc], by simp [setReg], upd_reg hreg _ _ _ (shr_sound hr),
          lsb_sound hr, hout, upd_bit hoe _ _ _ (lsb_sound hr)⟩
      · exact ⟨by simp [setReg, hpc], by simp [setReg], upd_reg hreg _ _ _ (shr_sound hr),
          lsb_sound hr, upd_bit hout _ _ _ (lsb_sound hr), hoe⟩
    · -- INBIT
      simp only [Option.some.injEq] at h; subst h
      by_cases hp : (BitVec.extractLsb' 1 1 (BitVec.extractLsb' 0 8 inst) == 1#1) = true <;>
      simp only [hp, if_true, if_false, Bool.false_eq_true]
      · refine ⟨by simp [setReg, hpc], by simp [setReg], fun j => ?_, trivial, hout, hoe⟩
        rw [getReg_setReg]
        split
        · next hj => simp only [beq_iff_eq] at hj; subst hj; exact hreg _
        · exact hreg j
      · exact ⟨by simp [setReg, hpc], by simp [setReg], upd_reg hreg _ _ _ trivial, trivial,
          hout, hoe⟩
    · -- WAITPIN
      cases first
      · simp at h
      · simp only [if_true, Option.some.injEq] at h; subst h
        have hw := (hf rfl).1 (by rw [hop]; rfl)
        simp only [waitMet] at hw
        rw [if_pos hw]
        exact ⟨by simp [hpc], rfl, hreg, hcy, hout, hoe⟩
    · -- JMP
      rcases bv2_cases (BitVec.extractLsb' 10 2 inst) with hc | hc | hc | hc <;>
      simp only [hc, BitVec.reduceBEq, if_true, if_false, Bool.false_eq_true] at h ⊢
      · simp only [Option.map_some, Option.some.injEq] at h; subst h
        exact ⟨by simp, rfl, hreg, hcy, hout, hoe⟩
      · cases hk : (a.reg (BitVec.extractLsb' 8 2 inst)).known with
        | none => simp [hk] at h
        | some v =>
          simp only [hk, Option.map_some, Option.some.injEq] at h; subst h
          rw [AVal.known_sound hk (hreg _)]
          exact ⟨by simp [hpc], rfl, hreg, hcy, hout, hoe⟩
      · cases hk : (a.reg (BitVec.extractLsb' 8 2 inst)).known with
        | none => simp [hk] at h
        | some v =>
          simp only [hk, Option.map_some, Option.some.injEq] at h; subst h
          rw [AVal.known_sound hk (hreg _)]
          exact ⟨by simp [hpc], rfl, hreg, hcy, hout, hoe⟩
      · cases hk : a.carry.known with
        | none => simp [hk] at h
        | some v =>
          simp only [hk, Option.map_some, Option.some.injEq] at h; subst h
          have hcv := ABit.known_sound hk hcy
          rw [hcv] at hcy ⊢
          exact ⟨by simp [hpc], rfl, hreg, hcy, hout, hoe⟩
    · -- DJNZ
      cases hk : (a.reg (BitVec.extractLsb' 10 2 inst)).known with
      | none => simp [hk] at h
      | some v =>
        simp only [hk, Option.some.injEq] at h; subst h
        rw [AVal.known_sound hk (hreg _)]
        exact ⟨by simp [setReg, hpc], by simp [setReg], upd_reg hreg _ _ _ rfl, hcy, hout, hoe⟩
    · -- WAITR
      cases hk : (a.reg (BitVec.extractLsb' 10 2 inst)).known with
      | none => simp [hk] at h
      | some v =>
        simp only [hk, Option.map_some, Option.some.injEq] at h; subst h
        rw [AVal.known_sound hk (hreg _)]
        exact ⟨by simp [hpc], rfl, hreg, hcy, hout, hoe⟩
    · -- EVTOUT
      simp only [Option.some.injEq] at h; subst h
      exact ⟨by simp [hpc], by simp, hreg, hcy, hout, hoe⟩
    · -- HOST_IO
      rcases bv2_cases (BitVec.extractLsb' 8 2 inst) with hc | hc | hc | hc <;>
      simp only [hc, BitVec.reduceBEq, if_true, if_false, Bool.false_eq_true] at h ⊢
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨by simp [hpc], by simp, hreg, hcy, hout, hoe⟩
      · cases first
        · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at h; subst h
          exact ⟨by simp [setReg, hpc], by simp [setReg], upd_reg hreg _ _ _ trivial, trivial,
            hout, hoe⟩
        · simp only [if_true, Option.some.injEq] at h; subst h
          obtain ⟨hv, hb⟩ := (hf rfl).2 (by rw [hop]; rfl) hc
          refine ⟨by simp [setReg, hpc], by simp [setReg], upd_reg hreg _ _ _ ?_, ?_, hout, hoe⟩
          · simp [AVal.Approx, hb]
          · simp [ABit.Approx, setReg, hv]
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨by simp [setReg, hpc], by simp [setReg], upd_reg hreg _ _ _ trivial, hcy, hout, hoe⟩
      · simp at h
  · have hd' : (a.delay != 0#8) = true := by simpa using hd
    simp only [astep, hd', if_true, Option.some.injEq] at h
    subst h
    have hsd : (s.delay != 0#8) = true := by rw [hdl]; exact hd'
    simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hsd, if_true]
    exact ⟨hpc, by simp [hdl], hreg, hcy, hout, hoe⟩


/-- **Segment soundness.** For every program `rom`, if the abstract run from `a` succeeds with
    trace `tr`, then for every concrete state `s` that `a` describes and every input sequence
    `inp` (satisfying the first-cycle assumption), the `τ`-th abstract state of the trace
    describes the concrete lane state after `τ` cycles. -/
theorem seg_sound {rom : BitVec 6 → BitVec 16} {head : BitVec 6} {byte : BitVec 8} :
    ∀ (fuel : Nat) (first : Bool) (a : AState) (tr : List AState) (s : LaneState)
      (inp : Nat → LaneIn),
    seg rom head fuel first a = some tr → Approx byte a s →
    (first = true → FirstOk (rom s.pc) s (inp 0) byte) →
    ∀ τ b, tr[τ]? = some b → Approx byte b (runF rom inp s τ)
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [seg] at h
  | fuel + 1, first, a, tr, s, inp, h, hA, hf, τ, b, hb => by
    unfold seg at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      cases τ with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb; exact hA
      | succ τ => simp at hb
    · cases ha : astep rom first a with
      | none => simp [ha] at h
      | some a' =>
        simp only [ha, Option.map_eq_some_iff] at h
        obtain ⟨tr', htr', rfl⟩ := h
        cases τ with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb; exact hA
        | succ τ =>
          simp only [List.getElem?_cons_succ] at hb
          rw [runF_succ]
          exact seg_sound fuel false a' tr' _ _ htr' (astep_sound ha hA hf) (by simp) τ b hb

/-! ## Facts about single concrete cycles -/

theorem stepIn_prevInPin (rom : BitVec 6 → BitVec 16) (s : LaneState) (i : LaneIn) :
    (stepIn rom s i).prevInPin = i.inPin := by
  have hset : ∀ (x : LaneState) (rd : BitVec 2) (v : BitVec 8),
      (setReg x rd v).prevInPin = x.prevInPin := fun _ _ _ => rfl
  unfold stepIn stepLane
  simp only [Bool.not_true, Bool.false_eq_true, if_false, apply_ite LaneState.prevInPin, hset,
    ite_self]

/-- After any cycle, `prevInPin` holds the pins the lane saw on that cycle. -/
theorem runF_prevInPin (rom : BitVec 6 → BitVec 16) (inp : Nat → LaneIn) (s : LaneState)
    (n : Nat) : (runF rom inp s (n + 1)).prevInPin = (inp n).inPin := by
  rw [runF_succ', stepIn_prevInPin]

/-- `INBIT` on pin `p`: the carry after the cycle is the pin's value on that cycle. -/
theorem stepIn_inbit_carry (rom : BitVec 6 → BitVec 16) (s : LaneState) (i : LaneIn)
    (hd : s.delay = 0#8) (hop : BitVec.extractLsb' 12 4 (rom s.pc) = Op.INBIT) :
    (stepIn rom s i).carry = getBit4 i.inPin (BitVec.extractLsb' 8 2 (rom s.pc)) := by
  unfold stepIn
  generalize rom s.pc = inst at hop ⊢
  simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd, bne_self_eq_false, hop,
    Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, BitVec.reduceBEq,
    if_true]
  simp [setReg]

/-- A `WAITPIN` whose condition is false stalls: only the untracked fields move. -/
theorem stepIn_wait_stall (rom : BitVec 6 → BitVec 16) (s : LaneState) (i : LaneIn)
    (hd : s.delay = 0#8) (hop : BitVec.extractLsb' 12 4 (rom s.pc) = Op.WAITPIN)
    (hw : waitMet (rom s.pc) s.prevInPin i.inPin = false) :
    stepIn rom s i = { s with evtOut := 0#4, prevInPin := i.inPin, hostTxVld := 0#1 } := by
  unfold stepIn
  generalize rom s.pc = inst at hop hw ⊢
  simp only [waitMet] at hw
  simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd, bne_self_eq_false, hop,
    Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN,
    BitVec.reduceBEq, if_true, hw]

/-- A stalled `WAITPIN` keeps every tracked field. -/
theorem approx_wait_stall {rom : BitVec 6 → BitVec 16} {byte : BitVec 8} {a : AState}
    {s : LaneState} {i : LaneIn} (hA : Approx byte a s) (hd : a.delay = 0#8)
    (hop : BitVec.extractLsb' 12 4 (rom a.pc) = Op.WAITPIN)
    (hw : waitMet (rom a.pc) s.prevInPin i.inPin = false) :
    Approx byte a (stepIn rom s i) := by
  rw [← hA.pc] at hop hw
  rw [stepIn_wait_stall rom s i (hA.delay.trans hd) hop hw]
  exact ⟨hA.pc, hA.delay, hA.reg, hA.carry, hA.out, hA.oe⟩

end Plumb.Timing
