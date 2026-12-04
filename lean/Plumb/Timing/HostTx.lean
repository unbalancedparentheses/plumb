import Plumb.Timing.Abstract

/-!
# `HOST_TX` cadence contract (`Plumb.Timing.HostTx`)

The serializer theorems (`Plumb.Proofs.EthTxFrame`) need to know on which cycles the source
lane hands bytes over, and which bytes. This file extends the timing checker with that
contract, proved sound once for every program.

* `astepX` is `astep` plus the ALU on known operands (constant folding), so counters kept in
  registers (`INC r1`) stay known.
* `analyzeHostTx` runs the abstract interpreter from the reset lane state to a parking loop
  (`JMP head` at the head) and reads off, cycle by cycle, what the lane publishes with `HOST_TX`
  (`pushLane`: the registered `hostTxVld` / `hostTx` the serializer reads one cycle later).
* `checkHostTx rom c evs` accepts if that run succeeds, parks, and the `HOST_TX` events are
  exactly `evs` (cycle of issue, byte).
* `cadenceOk B evs` checks the events against a serializer with bit period `B`: each byte
  arrives while the previous one is on the wire (`Plumb.Proofs.EthFeeder.sched_implies_SchedHyp`
  turns this into the serializer's hand-over hypothesis).

`checkHostTx_sound`: if it accepts, then for **every** input sequence, after cycle `n` the lane
publishes exactly `evAt evs n` (the byte issued on cycle `n`, or nothing), for every `n`,
including forever after parking. Kernel-checked.
-/

namespace Plumb.Timing

open Plumb.Spec Plumb.Firmware

/-! ## The ALU on known operands -/

/-- The ALU result, exactly as `stepLane` computes it. -/
def aluRes (sub : BitVec 4) (vrd vrs : BitVec 8) (c : BitVec 1) : BitVec 8 :=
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

/-- The ALU carry, exactly as `stepLane` computes it. -/
def aluCarry (sub : BitVec 4) (vrd vrs : BitVec 8) (c : BitVec 1) (imm : BitVec 8) : BitVec 1 :=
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

/-- One abstract cycle: `astep`, plus the ALU when both registers and the carry are known. -/
def astepX (rom : BitVec 6 → BitVec 16) (first : Bool) (a : AState) : Option AState :=
  if a.delay == 0#8 && opOf (rom a.pc) == Op.ALU then
    let inst := rom a.pc
    match (a.reg (rdOf inst)).known, (a.reg (rsOf inst)).known, a.carry.known with
    | some x, some y, some c =>
      let sub := BitVec.extractLsb' 0 4 (immOf inst)
      some { a with
        pc    := a.pc + 1#6
        carry := .const (aluCarry sub x y c (immOf inst))
        reg   := upd a.reg (rdOf inst) (.const (aluRes sub x y c)) }
    | _, _, _ => none
  else astep rom first a

/-- `seg` with `astepX`. -/
def segX (rom : BitVec 6 → BitVec 16) (head : BitVec 6) :
    Nat → Bool → AState → Option (List AState)
  | 0, _, _ => none
  | fuel + 1, first, a =>
    if !first && atStop rom head a then some [a]
    else match astepX rom first a with
      | some a' => (segX rom head fuel false a').map (a :: ·)
      | none => none

/-! ## Soundness of the ALU extension -/

theorem astepX_sound {rom : BitVec 6 → BitVec 16} {first : Bool} {a a' : AState} {s : LaneState}
    {i : LaneIn} {byte : BitVec 8} (h : astepX rom first a = some a') (hA : Approx byte a s)
    (hf : first = true → FirstOk (rom s.pc) s i byte) :
    Approx byte a' (stepIn rom s i) := by
  unfold astepX at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hd, hop⟩ := hc
    obtain ⟨hpc, hdl, hreg, hcy, hout, hoe⟩ := hA
    have hsd : s.delay = 0#8 := hdl.trans hd
    dsimp only at h
    cases hx : (a.reg (rdOf (rom a.pc))).known with
    | none => simp [hx] at h
    | some x =>
    cases hy : (a.reg (rsOf (rom a.pc))).known with
    | none => simp [hx, hy] at h
    | some y =>
    cases hc' : a.carry.known with
    | none => simp [hx, hy, hc'] at h
    | some c =>
      simp only [hx, hy, hc', Option.some.injEq] at h; subst h
      have ex := AVal.known_sound hx (hreg _)
      have ey := AVal.known_sound hy (hreg _)
      have ec := ABit.known_sound hc' hcy
      unfold stepIn
      rw [hpc]
      simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hsd, bne_self_eq_false]
      simp only [opOf] at hop
      generalize rom a.pc = inst at hop ex ey ⊢
      simp only [hop, Op.NOP, Op.LDI, Op.ALU, BitVec.reduceBEq, Bool.false_eq_true, if_false,
        if_true]
      refine ⟨by simp [setReg, hpc], by simp [setReg, hsd, hd], upd_reg hreg _ _ _ ?_, ?_, hout, hoe⟩
      · show _ = aluRes _ x y c
        rw [← ex, ← ey, ← ec]; rfl
      · show _ = aluCarry _ x y c _
        simp only [setReg]
        rw [← ex, ← ey, ← ec]; rfl
  · exact astep_sound h hA hf

/-- **Segment soundness** for `segX`, as `seg_sound`. -/
theorem segX_sound {rom : BitVec 6 → BitVec 16} {head : BitVec 6} {byte : BitVec 8} :
    ∀ (fuel : Nat) (first : Bool) (a : AState) (tr : List AState) (s : LaneState)
      (inp : Nat → LaneIn),
    segX rom head fuel first a = some tr → Approx byte a s →
    (first = true → FirstOk (rom s.pc) s (inp 0) byte) →
    ∀ τ b, tr[τ]? = some b → Approx byte b (runF rom inp s τ)
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [segX] at h
  | fuel + 1, first, a, tr, s, inp, h, hA, hf, τ, b, hb => by
    unfold segX at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      cases τ with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb; exact hA
      | succ τ => simp at hb
    · cases ha : astepX rom first a with
      | none => simp [ha] at h
      | some a' =>
        simp only [ha, Option.map_eq_some_iff] at h
        obtain ⟨tr', htr', rfl⟩ := h
        cases τ with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb; exact hA
        | succ τ =>
          simp only [List.getElem?_cons_succ] at hb
          rw [runF_succ]
          exact segX_sound fuel false a' tr' _ _ htr' (astepX_sound ha hA hf) (by simp) τ b hb

/-! ## What the lane publishes -/

/-- What the lane publishes to the serializer after a cycle: the registered `HOST_TX` byte, if
    the cycle issued one. -/
def pushLane (l : LaneState) : Option (BitVec 8) :=
  if l.hostTxVld == 1#1 then some l.hostTx else none

/-- Does the lane, in abstract state `a`, issue `HOST_TX` this cycle? -/
def isTx (rom : BitVec 6 → BitVec 16) (a : AState) : Bool :=
  a.delay == 0#8 && opOf (rom a.pc) == Op.HOST_IO && rsOf (rom a.pc) == 0#2

/-- What the cycle from `a` publishes: `some none` (nothing), `some (some v)` (byte `v`), or
    `none` if the byte is not known. -/
def absPush (rom : BitVec 6 → BitVec 16) (a : AState) : Option (Option (BitVec 8)) :=
  if isTx rom a then (a.reg (rdOf (rom a.pc))).known.map some else some none

/-- The abstract state of the lane after reset (`{}`): everything known and zero. -/
def zeroState : AState :=
  { pc := 0#6, delay := 0#8, reg := fun _ => .const 0#8, carry := .const 0#1,
    out := fun _ => .const 0#1, oe := fun _ => .const 0#1 }

/-- A `HOST_TX` cadence contract: run from reset to the parking loop at `head`. -/
structure HostTxContract where
  head : BitVec 6
  fuel : Nat

/-- What a trace publishes, cycle by cycle, provided it ends at `head` with no pending delay. -/
def pushesTo (rom : BitVec 6 → BitVec 16) (head : BitVec 6) :
    List AState → Option (List (Option (BitVec 8)))
  | [] => none
  | [l] => if l.pc == head && l.delay == 0#8 then some [] else none
  | a :: b :: rest =>
    match absPush rom a, pushesTo rom head (b :: rest) with
    | some p, some ps => some (p :: ps)
    | _, _ => none

/-- Run from reset to `head`; what the lane publishes after each cycle of the run. -/
def analyzeHostTx (rom : BitVec 6 → BitVec 16) (c : HostTxContract) :
    Option (List (Option (BitVec 8))) :=
  (segX rom c.head c.fuel false zeroState).bind (pushesTo rom c.head)

/-- `(cycle, byte)` for every `some` in a publish list, starting at cycle `n`. -/
def schedOf : Nat → List (Option (BitVec 8)) → List (Nat × BitVec 8)
  | _, [] => []
  | n, none :: ps => schedOf (n + 1) ps
  | n, some v :: ps => (n, v) :: schedOf (n + 1) ps

/-- The byte issued on cycle `n` according to the schedule `evs`. -/
def evAt (evs : List (Nat × BitVec 8)) (n : Nat) : Option (BitVec 8) :=
  (evs.find? (fun e => e.1 == n)).map (·.2)

/-- The head is a parking loop: `JMP head`, unconditional. -/
def parks (rom : BitVec 6 → BitVec 16) (head : BitVec 6) : Bool :=
  opOf (rom head) == Op.JMP && rdOf (rom head) == 0#2 &&
    BitVec.extractLsb' 0 6 (immOf (rom head)) == head

/-- **The `HOST_TX` cadence checker.** Accepts if the run from reset reaches the parking loop,
    every published byte is known, and the published bytes are exactly `evs`. -/
def checkHostTx (rom : BitVec 6 → BitVec 16) (c : HostTxContract)
    (evs : List (Nat × BitVec 8)) : Bool :=
  match analyzeHostTx rom c with
  | some ps => parks rom c.head && schedOf 0 ps == evs
  | none => false

/-! ## Soundness of the contract -/

theorem hostTxVld_setReg (s : LaneState) (rd : BitVec 2) (v : BitVec 8) :
    (setReg s rd v).hostTxVld = s.hostTxVld := rfl

/-- What one concrete cycle publishes: the source register of a `HOST_TX` issued this cycle,
    or nothing. Every program, every input. -/
theorem stepIn_push (rom : BitVec 6 → BitVec 16) (s : LaneState) (i : LaneIn) :
    pushLane (stepIn rom s i) =
      if s.delay = 0#8 ∧ opOf (rom s.pc) = Op.HOST_IO ∧ rsOf (rom s.pc) = 0#2
      then some (getReg s (rdOf (rom s.pc))) else none := by
  unfold stepIn
  generalize rom s.pc = inst
  by_cases hd : s.delay = 0#8
  · simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd, bne_self_eq_false,
      true_and, opOf, rsOf, rdOf]
    rcases bv4_cases (BitVec.extractLsb' 12 4 inst) with hop | hop | hop | hop | hop | hop | hop |
      hop | hop | hop | hop | hop | hop | hop | hop | hop <;>
    simp only [hop, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT,
      Op.WAITPIN, Op.JMP, Op.DJNZ, Op.WAITR, Op.EVTOUT, Op.WAITEVT, Op.CODEC, Op.HOST_IO,
      BitVec.reduceBEq, Bool.false_eq_true, if_false, if_true, false_and, true_and] <;>
    first
    | rfl
    | (split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))))
    | (rcases bv2_cases (BitVec.extractLsb' 8 2 inst) with hc | hc | hc | hc <;>
       simp only [hc, BitVec.reduceBEq, if_true, if_false, Bool.false_eq_true] <;>
       first | rfl | simp [pushLane])
  · have hd' : (s.delay != 0#8) = true := by simpa using hd
    simp [stepLane, hd', hd, pushLane]

theorem absPush_sound {rom : BitVec 6 → BitVec 16} {a : AState} {s : LaneState} {byte : BitVec 8}
    {o : Option (BitVec 8)} (hA : Approx byte a s) (h : absPush rom a = some o) (i : LaneIn) :
    pushLane (stepIn rom s i) = o := by
  rw [stepIn_push, hA.pc, hA.delay]
  unfold absPush isTx at h
  by_cases hc : a.delay = 0#8 ∧ opOf (rom a.pc) = Op.HOST_IO ∧ rsOf (rom a.pc) = 0#2
  · have hb : (a.delay == 0#8 && opOf (rom a.pc) == Op.HOST_IO && rsOf (rom a.pc) == 0#2) = true := by
      simp [hc.1, hc.2.1, hc.2.2]
    rw [if_pos hc]
    rw [if_pos hb] at h
    cases hk : (a.reg (rdOf (rom a.pc))).known with
    | none => simp [hk] at h
    | some v =>
      simp only [hk, Option.map_some, Option.some.injEq] at h
      rw [← h, AVal.known_sound hk (hA.reg _)]
  · have hb : (a.delay == 0#8 && opOf (rom a.pc) == Op.HOST_IO && rsOf (rom a.pc) == 0#2) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h1 : a.delay = 0#8
      · by_cases h2 : opOf (rom a.pc) = Op.HOST_IO
        · exact Or.inr (fun h3 => hc ⟨h1, h2, h3⟩)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    rw [if_neg hc]
    rw [if_neg (by simp [hb])] at h
    simp only [Option.some.injEq] at h
    exact h

theorem pushesTo_spec {rom : BitVec 6 → BitVec 16} {head : BitVec 6} :
    ∀ (tr : List AState) (ps : List (Option (BitVec 8))), pushesTo rom head tr = some ps →
    tr.length = ps.length + 1 ∧
    (∀ n (hn : n < ps.length), ∃ a, tr[n]? = some a ∧ absPush rom a = some ps[n]) ∧
    ∃ l, tr[ps.length]? = some l ∧ l.pc = head ∧ l.delay = 0#8
  | [], _, h => by simp [pushesTo] at h
  | [l], ps, h => by
    simp only [pushesTo] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      refine ⟨rfl, fun n hn => by simp at hn, l, rfl, hc.1, hc.2⟩
    · simp at h
  | a :: b :: rest, ps, h => by
    simp only [pushesTo] at h
    split at h
    · next p ps' hp hps =>
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hl, hn, l, hl1, hl2⟩ := pushesTo_spec (b :: rest) ps' hps
      refine ⟨by simp only [List.length_cons] at hl ⊢; omega, fun n hn' => ?_, l, ?_, hl2⟩
      · cases n with
        | zero => exact ⟨a, rfl, hp⟩
        | succ n =>
          obtain ⟨x, hx, hx'⟩ := hn n (by simp at hn'; omega)
          exact ⟨x, by simpa using hx, by simpa using hx'⟩
      · simpa using hl1
    · simp at h

theorem approx_zero (byte : BitVec 8) : Approx byte zeroState ({} : LaneState) := by
  refine ⟨rfl, rfl, fun i => ?_, rfl, fun i => ?_, fun i => ?_⟩ <;>
  rcases bv2_cases i with h | h | h | h <;> subst h <;> rfl

/-- **What the run to the parking loop publishes.** If `analyzeHostTx` succeeds, then from any
    lane state the reset state describes, for every input: after cycle `n` of the run the lane
    publishes exactly entry `n`, and at the end it is at the head with no pending delay. -/
theorem analyzeHostTx_sound {rom : BitVec 6 → BitVec 16} {c : HostTxContract}
    {ps : List (Option (BitVec 8))} (h : analyzeHostTx rom c = some ps) {byte : BitVec 8}
    {s : LaneState} (hA : Approx byte zeroState s) (inp : Nat → LaneIn) :
    (∀ n (hn : n < ps.length), pushLane (runF rom inp s (n + 1)) = ps[n]) ∧
    (runF rom inp s ps.length).pc = c.head ∧ (runF rom inp s ps.length).delay = 0#8 := by
  unfold analyzeHostTx at h
  cases hs : segX rom c.head c.fuel false zeroState with
  | none => simp [hs] at h
  | some tr =>
    simp only [hs, Option.bind_some] at h
    have hsnd := segX_sound (byte := byte) c.fuel false zeroState tr s inp hs hA (by simp)
    obtain ⟨-, hn, l, hl, hpc, hdl⟩ := pushesTo_spec tr ps h
    refine ⟨fun n hn' => ?_, ?_, ?_⟩
    · obtain ⟨a, ha, hp⟩ := hn n hn'
      rw [runF_succ']
      exact absPush_sound (hsnd n a ha) hp _
    · rw [(hsnd _ l hl).pc, hpc]
    · rw [(hsnd _ l hl).delay, hdl]

/-- At a parking loop the lane stays, publishing nothing. -/
theorem stepIn_parked {rom : BitVec 6 → BitVec 16} {head : BitVec 6} (hp : parks rom head = true)
    {s : LaneState} (hpc : s.pc = head) (hd : s.delay = 0#8) (i : LaneIn) :
    (stepIn rom s i).pc = head ∧ (stepIn rom s i).delay = 0#8 ∧ pushLane (stepIn rom s i) = none := by
  unfold parks at hp
  simp only [Bool.and_eq_true, beq_iff_eq, opOf, rdOf, immOf] at hp
  obtain ⟨⟨hop, hrd⟩, ht⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · unfold stepIn
    rw [hpc]
    simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd, bne_self_eq_false]
    generalize rom head = inst at hop hrd ht ⊢
    simp [hop, hrd, ht, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT,
      Op.INBIT, Op.WAITPIN, Op.JMP]
  · unfold stepIn
    rw [hpc]
    simp only [stepLane, Bool.not_true, Bool.false_eq_true, if_false, hd, bne_self_eq_false]
    generalize rom head = inst at hop hrd ht ⊢
    simp [hop, hrd, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT,
      Op.INBIT, Op.WAITPIN, Op.JMP]
  · rw [stepIn_push, hpc, if_neg]
    intro h
    have := h.2.1
    simp only [opOf] at this
    rw [hop] at this
    exact absurd this (by decide)

theorem runF_parked {rom : BitVec 6 → BitVec 16} {head : BitVec 6} (hp : parks rom head = true)
    (inp : Nat → LaneIn) {s : LaneState} (hpc : s.pc = head) (hd : s.delay = 0#8) (k : Nat) :
    (runF rom inp s k).pc = head ∧ (runF rom inp s k).delay = 0#8 ∧
      pushLane (runF rom inp s (k + 1)) = none := by
  induction k with
  | zero =>
    have := stepIn_parked hp hpc hd (inp 0)
    exact ⟨hpc, hd, by rw [runF_succ']; exact this.2.2⟩
  | succ k ih =>
    have h1 := stepIn_parked hp ih.1 ih.2.1 (inp k)
    have h2 := stepIn_parked hp h1.1 h1.2.1 (inp (k + 1))
    refine ⟨by rw [runF_succ']; exact h1.1, by rw [runF_succ']; exact h1.2.1, ?_⟩
    rw [runF_succ', runF_succ']; exact h2.2.2

theorem evAt_schedOf : ∀ (ps : List (Option (BitVec 8))) (m n : Nat),
    evAt (schedOf m ps) n = if m ≤ n then (ps[n - m]?).join else none
  | [], m, n => by
    simp only [schedOf, evAt, List.find?_nil, Option.map_none, List.getElem?_nil, Option.join_none]
    split <;> rfl
  | none :: ps, m, n => by
    simp only [schedOf]
    rw [evAt_schedOf ps (m + 1) n]
    by_cases h1 : m + 1 ≤ n
    · rw [if_pos h1, if_pos (by omega), show n - m = (n - (m + 1)) + 1 by omega]; simp
    · rw [if_neg h1]
      by_cases h2 : m ≤ n
      · rw [if_pos h2, show n - m = 0 by omega]; simp
      · rw [if_neg h2]
  | some v :: ps, m, n => by
    simp only [schedOf, evAt, List.find?_cons]
    by_cases h : m = n
    · subst h; simp
    · have : (m == n) = false := by simpa using h
      simp only [this]
      have ih := evAt_schedOf ps (m + 1) n
      simp only [evAt] at ih
      rw [ih]
      by_cases h1 : m + 1 ≤ n
      · rw [if_pos h1, if_pos (by omega), show n - m = (n - (m + 1)) + 1 by omega]; simp
      · rw [if_neg h1, if_neg (by omega)]

/-- **`HOST_TX` cadence contract, sound for every program.** If `checkHostTx rom c evs` accepts,
    then for every lane state the reset state describes (in particular `{}`) and every input
    sequence, after each cycle `n` the lane publishes exactly `evAt evs n`: the byte of the
    `HOST_TX` issued on cycle `n`, or nothing; forever, including after it parks. -/
theorem checkHostTx_sound {rom : BitVec 6 → BitVec 16} {c : HostTxContract}
    {evs : List (Nat × BitVec 8)} (h : checkHostTx rom c evs = true) {byte : BitVec 8}
    {s : LaneState} (hA : Approx byte zeroState s) (inp : Nat → LaneIn) (n : Nat) :
    pushLane (runF rom inp s (n + 1)) = evAt evs n := by
  unfold checkHostTx at h
  cases ha : analyzeHostTx rom c with
  | none => simp [ha] at h
  | some ps =>
    simp only [ha, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hpk, hev⟩ := h
    obtain ⟨hn, hpc, hd⟩ := analyzeHostTx_sound ha hA inp
    rw [← hev, evAt_schedOf, if_pos (Nat.zero_le _), Nat.sub_zero]
    by_cases hl : n < ps.length
    · rw [hn n hl, List.getElem?_eq_getElem hl]; rfl
    · rw [List.getElem?_eq_none (by omega)]
      have := (runF_parked hpk (fun k => inp (k + ps.length)) hpc hd (n - ps.length)).2.2
      rw [← runF_add, show ps.length + (n - ps.length + 1) = n + 1 by omega] at this
      exact this

/-! ## Cadence against a bit period -/

/-- Cycle of event `j`. -/
def evCycle (evs : List (Nat × BitVec 8)) (j : Nat) : Nat := (evs.getD j (0, 0#8)).1
/-- Byte of event `j`. -/
def evByte (evs : List (Nat × BitVec 8)) (j : Nat) : BitVec 8 := (evs.getD j (0, 0#8)).2

theorem evAt_mem : ∀ (evs : List (Nat × BitVec 8)) (n : Nat) (v : BitVec 8),
    evAt evs n = some v → ∃ j, j < evs.length ∧ evCycle evs j = n
  | [], n, v, h => by simp [evAt] at h
  | e :: es, n, v, h => by
    simp only [evAt, List.find?_cons] at h
    by_cases he : e.1 = n
    · exact ⟨0, by simp, by simpa [evCycle] using he⟩
    · have : (e.1 == n) = false := by simpa using he
      simp only [this] at h
      obtain ⟨j, hj, hj'⟩ := evAt_mem es n v h
      exact ⟨j + 1, by simp; omega, by simpa [evCycle] using hj'⟩

/-- **The cadence condition** for bit period `B`, checked by evaluation: there is a first event;
    every event is found at its cycle (no two events on one cycle) and none comes before the
    first; and event `j + 1` comes while byte `j` is on the wire: between `Tq (8 + j) - 1` and
    `Tq (9 + j) - 1` cycles after the serializer sees event 0 (`Tq q = 2 + q·8·B`). -/
def cadenceOk (B : Nat) (evs : List (Nat × BitVec 8)) : Bool :=
  decide (0 < evs.length) &&
  (List.range evs.length).all (fun j =>
    evAt evs (evCycle evs j) == some (evByte evs j) && decide (evCycle evs 0 ≤ evCycle evs j)) &&
  (List.range (evs.length - 1)).all (fun j =>
    decide (2 + (8 + j) * (8 * B) - 1 ≤ evCycle evs (j + 1) - evCycle evs 0) &&
    decide (evCycle evs (j + 1) - evCycle evs 0 < 2 + (9 + j) * (8 * B) - 1))

theorem cadenceOk_spec {B : Nat} {evs : List (Nat × BitVec 8)} (h : cadenceOk B evs = true) :
    0 < evs.length ∧
    (∀ j, j < evs.length → evAt evs (evCycle evs j) = some (evByte evs j) ∧
      evCycle evs 0 ≤ evCycle evs j) ∧
    (∀ j, j + 1 < evs.length →
      2 + (8 + j) * (8 * B) - 1 ≤ evCycle evs (j + 1) - evCycle evs 0 ∧
      evCycle evs (j + 1) - evCycle evs 0 < 2 + (9 + j) * (8 * B) - 1) := by
  simp only [cadenceOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  exact ⟨h0, h1, fun j hj => h2 j (by omega)⟩

end Plumb.Timing
