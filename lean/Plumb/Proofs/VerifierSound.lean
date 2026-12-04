import Plumb.Proofs.ChipRefinement
import Plumb.Firmware.Run

/-!
# The on-chip checker is sound (`Plumb.Proofs.VerifierSound`)

`Plumb.Proofs.VerifierProofs` and `Plumb.Proofs.ChipRefinement` prove that the RTL's checker
registers hold exactly the spec's `ckStep` fold (`Rel.ck0 .. Rel.ck3`, part of `chip_refines`).
This file proves what that fold means:

* `checkProgram_iff`: `checkProgram p = true ↔ ProgramSafe p`.
* `safe_pc_in_bounds`: a lane running a `ProgramSafe` program, on any inputs, keeps its PC inside
  the program and only ever fetches legal words.
* `chip_safe_run`, `chip_runs_only_checked`, `chip_rejected_lane_idle`: on the chip model, from
  reset, on any input stream, with the debug override off, an enabled lane is running the program
  its checker accepted (`checkProgram` of the words in its instruction memory), with its PC inside
  that program; a lane whose program was rejected is never enabled.
* `rtl_runs_only_checked`, `rtl_rejected_lane_idle`, `rtl_checker_matches`: the same facts on the
  `PlumbCore` RTL registers and memories, through `chip_refines`.

All proofs here use only the kernel (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Plumb.Proofs.Verifier

open LambdaHDL Plumb.Spec Plumb.RTL Plumb.Firmware Plumb.Proofs Plumb.Proofs.Chip

/-! ## The fold computes `ProgramSafe` -/

/-- What `ckFeed {} 0 p` knows about `p`. -/
structure FeedOK (p : List (BitVec 16)) (st : CkState) : Prop where
  bad  : ¬ (∀ i (h : i < p.length), wordLegal p[i] = true) → st.err = 1#1
  err0 : (∀ i (h : i < p.length), wordLegal p[i] = true) → st.err = 0#1
  cnt  : (∀ i (h : i < p.length), wordLegal p[i] = true) → st.cnt.toNat = p.length
  le   : (∀ i (h : i < p.length), wordLegal p[i] = true) →
    ∀ i (h : i < p.length), isJump p[i] = true → (jumpTarget p[i]).toNat ≤ st.maxTgt.toNat
  wit  : (∀ i (h : i < p.length), wordLegal p[i] = true) →
    st.maxTgt = 0#6 ∨ ∃ i, ∃ h : i < p.length, isJump p[i] = true ∧ jumpTarget p[i] = st.maxTgt
  last : (∀ i (h : i < p.length), wordLegal p[i] = true) →
    st.lastJmp = (if isJmpAlways (p.getLast?.getD 0#16) then 1#1 else 0#1)

theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by bv_omega

theorem ckStep_zero (st : CkState) (w : BitVec 16) : ckStep st 0#6 w = ckStep {} 0#6 w := by
  simp [ckStep]

theorem ckStep_ne (st : CkState) (a : BitVec 6) (w : BitVec 16) (ha : a ≠ 0#6) :
    ckStep st a w =
      if st.err == 1#1 then st
      else if !(((0#1 ++ a) == st.cnt) && wordLegal w) then { st with err := 1#1, addr := a }
      else
        { cnt := st.cnt + 1#7, err := 0#1,
          addr := if isJump w && BitVec.ult st.maxTgt (jumpTarget w) then a else st.addr,
          maxTgt := if isJump w && BitVec.ult st.maxTgt (jumpTarget w) then jumpTarget w else st.maxTgt,
          lastJmp := if isJmpAlways w then 1#1 else 0#1 } := by
  simp [ckStep, ha]

theorem toNat_zero_append6 (a : BitVec 6) : (0#1 ++ a).toNat = a.toNat := BitLemmas.toNat_zero_append a

/-- Induction from the right end of a list. -/
theorem snoc_ind {α : Type} {P : List α → Prop} (nil : P []) (snoc : ∀ l a, P l → P (l ++ [a]))
    (l : List α) : P l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons a r ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem getElem_snoc_lt {p : List (BitVec 16)} {w : BitVec 16} {i : Nat} (h : i < p.length) :
    (p ++ [w])[i]'(by simp; omega) = p[i] := List.getElem_append_left h

theorem getElem_snoc_eq {p : List (BitVec 16)} {w : BitVec 16} :
    (p ++ [w])[p.length]'(by simp) = w := by simp

theorem legal_snoc {p : List (BitVec 16)} {w : BitVec 16} :
    (∀ i (h : i < (p ++ [w]).length), wordLegal (p ++ [w])[i] = true) ↔
      (∀ i (h : i < p.length), wordLegal p[i] = true) ∧ wordLegal w = true := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h i (by simp; omega); rwa [getElem_snoc_lt hi] at this
    · have := h p.length (by simp); rwa [getElem_snoc_eq] at this
  · rintro ⟨h1, h2⟩ i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < p.length
    · rw [getElem_snoc_lt hlt]; exact h1 i hlt
    · have : i = p.length := by omega
      subst this; rw [getElem_snoc_eq]; exact h2

/-- The fold invariant. -/
theorem feedOK (p : List (BitVec 16)) (hp : p.length ≤ 64) : FeedOK p (ckFeed {} 0 p) := by
  induction p using snoc_ind with
  | nil =>
    refine ⟨fun h => absurd (fun i hi => absurd hi (Nat.not_lt_zero _)) h, fun _ => rfl,
      fun _ => rfl, fun _ i hi => absurd hi (Nat.not_lt_zero _), fun _ => Or.inl rfl, fun _ => ?_⟩
    simp [ckFeed]; rfl
  | snoc p w ih =>
    have hlen : p.length < 64 := by simp at hp; omega
    have ih := ih (by omega)
    rw [ckFeed_snoc, Nat.zero_add]
    generalize hst : ckFeed {} 0 p = st at ih
    have haN : (BitVec.ofNat 6 p.length).toNat = p.length := Nat.mod_eq_of_lt hlen
    rcases Nat.eq_zero_or_pos p.length with h0 | hpos
    · -- first word: the state was `{}`
      have hpn : p = [] := List.eq_nil_of_length_eq_zero h0
      subst hpn
      simp only [List.length_nil] at haN ⊢
      rw [show BitVec.ofNat 6 0 = 0#6 from rfl, ckStep_zero]
      by_cases hw : wordLegal w = true
      · have hall : ∀ i (h : i < ([] ++ [w]).length), wordLegal ([] ++ [w])[i] = true :=
          legal_snoc.2 ⟨fun i hi => absurd hi (Nat.not_lt_zero _), hw⟩
        have hs : ckStep {} 0#6 w =
            { cnt := 1#7, err := 0#1,
              addr := if isJump w && BitVec.ult 0#6 (jumpTarget w) then 0#6 else 0#6,
              maxTgt := if isJump w && BitVec.ult 0#6 (jumpTarget w) then jumpTarget w else 0#6,
              lastJmp := if isJmpAlways w then 1#1 else 0#1 } := by
          simp [ckStep, hw]
        rw [hs]
        refine ⟨fun h => absurd hall h, fun _ => rfl, fun _ => rfl, fun _ i hi hj => ?_,
          fun _ => ?_, fun _ => ?_⟩
        · simp only [List.nil_append, List.length_singleton] at hi
          have : i = 0 := by omega
          subst this
          simp only [List.nil_append, List.getElem_singleton] at hj ⊢
          by_cases hb : (isJump w && BitVec.ult 0#6 (jumpTarget w)) = true
          · simp [hb]
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            simp [hj, BitVec.ult] at hb
            simp [hb]
        · by_cases hb : (isJump w && BitVec.ult 0#6 (jumpTarget w)) = true
          · simp only [hb, ↓reduceIte]
            exact Or.inr ⟨0, by simp, by simpa using (Bool.and_eq_true _ _ ▸ hb).1, rfl⟩
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]; simp
        · simp
      · have hbad : ¬ ∀ i (h : i < ([] ++ [w]).length), wordLegal ([] ++ [w])[i] = true :=
          fun h => hw (legal_snoc.1 h).2
        have he : (ckStep {} 0#6 w).err = 1#1 := by simp [ckStep, hw]
        exact ⟨fun _ => he, fun h => absurd h hbad, fun h => absurd h hbad, fun h => absurd h hbad,
          fun h => absurd h hbad, fun h => absurd h hbad⟩
    · have ha : BitVec.ofNat 6 p.length ≠ 0#6 := by
        intro h
        have : p.length = 0 := by rw [← haN, h]; rfl
        omega
      rw [ckStep_ne _ _ _ ha]
      by_cases hall : ∀ i (h : i < p.length), wordLegal p[i] = true
      · have he := ih.err0 hall
        have hc := ih.cnt hall
        have hcnt : (0#1 ++ BitVec.ofNat 6 p.length) = st.cnt := by
          apply BitVec.eq_of_toNat_eq; rw [toNat_zero_append6, haN, hc]
        by_cases hw : wordLegal w = true
        · have hall' := legal_snoc.2 ⟨hall, hw⟩
          simp only [he, hcnt, hw, beq_self_eq_true, Bool.and_true, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, show ((0#1 : BitVec 1) == 1#1) = false from rfl]
          refine ⟨fun h => absurd hall' h, fun _ => rfl, fun _ => ?_, fun _ i hi hj => ?_,
            fun _ => ?_, fun _ => ?_⟩
          · simp only [BitVec.toNat_add, hc, List.length_append, List.length_singleton]
            simp; omega
          · simp only [List.length_append, List.length_singleton] at hi
            by_cases hb : (isJump w && BitVec.ult st.maxTgt (jumpTarget w)) = true
            · simp only [hb, ↓reduceIte]
              by_cases hlt : i < p.length
              · rw [getElem_snoc_lt hlt] at hj ⊢
                have := ih.le hall i hlt hj
                simp [BitVec.ult] at hb; omega
              · have : i = p.length := by omega
                subst this; rw [getElem_snoc_eq]; exact Nat.le_refl _
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]
              by_cases hlt : i < p.length
              · rw [getElem_snoc_lt hlt] at hj ⊢; exact ih.le hall i hlt hj
              · have : i = p.length := by omega
                subst this; rw [getElem_snoc_eq] at hj ⊢
                simp [hj, BitVec.ult] at hb; omega
          · by_cases hb : (isJump w && BitVec.ult st.maxTgt (jumpTarget w)) = true
            · simp only [hb, ↓reduceIte]
              exact Or.inr ⟨p.length, by simp, by rw [getElem_snoc_eq]; exact (Bool.and_eq_true _ _ ▸ hb).1,
                by rw [getElem_snoc_eq]⟩
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]
              rcases ih.wit hall with h | ⟨i, hi, hj, ht⟩
              · exact Or.inl h
              · exact Or.inr ⟨i, by simp; omega, by rw [getElem_snoc_lt hi]; exact hj,
                  by rw [getElem_snoc_lt hi]; exact ht⟩
          · simp
        · have hbad : ¬ ∀ i (h : i < (p ++ [w]).length), wordLegal (p ++ [w])[i] = true :=
            fun h => hw (legal_snoc.1 h).2
          simp only [he, hcnt, hw, beq_self_eq_true, Bool.and_false, Bool.not_false,
            ↓reduceIte, show ((0#1 : BitVec 1) == 1#1) = false from rfl, Bool.false_eq_true]
          exact ⟨fun _ => rfl, fun h => absurd h hbad, fun h => absurd h hbad,
            fun h => absurd h hbad, fun h => absurd h hbad, fun h => absurd h hbad⟩
      · have hbad : ¬ ∀ i (h : i < (p ++ [w]).length), wordLegal (p ++ [w])[i] = true :=
          fun h => hall (legal_snoc.1 h).1
        have he := ih.bad hall
        simp only [he, beq_self_eq_true, ↓reduceIte]
        exact ⟨fun _ => he, fun h => absurd h hbad, fun h => absurd h hbad,
          fun h => absurd h hbad, fun h => absurd h hbad, fun h => absurd h hbad⟩

/-- **The checker decides `ProgramSafe`.** -/
theorem checkProgram_iff (p : List (BitVec 16)) : checkProgram p = true ↔ ProgramSafe p := by
  unfold checkProgram ProgramSafe
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlen, hv⟩ := h
    have F := feedOK p hlen
    simp only [ckVerified, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨he, hl⟩, hu⟩ := hv
    have hall : ∀ i (h : i < p.length), wordLegal p[i] = true := by
      intro i hi
      cases hw : wordLegal p[i]
      · have := F.bad (fun h => by rw [h i hi] at hw; cases hw)
        rw [he] at this; exact absurd this (by decide)
      · rfl
    have hc := F.cnt hall
    simp only [BitVec.ult, toNat_zero_append6, decide_eq_true_eq] at hu
    refine ⟨by omega, hlen, hall, fun i hi hj => ?_, ?_⟩
    · have := F.le hall i hi hj; omega
    · have := F.last hall; rw [hl] at this
      cases hj : isJmpAlways (p.getLast?.getD 0#16)
      · simp [hj] at this
      · rfl
  · rintro ⟨hpos, hlen, hall, hjmp, hlast⟩
    have F := feedOK p hlen
    simp only [Bool.and_eq_true, decide_eq_true_eq, ckVerified, beq_iff_eq]
    refine ⟨hlen, ⟨⟨F.err0 hall, ?_⟩, ?_⟩⟩
    · rw [F.last hall, hlast]; rfl
    · simp only [BitVec.ult, toNat_zero_append6, decide_eq_true_eq, F.cnt hall]
      rcases F.wit hall with h | ⟨i, hi, hj, ht⟩
      · rw [h]; simpa using hpos
      · rw [← ht]; exact hjmp i hi hj

/-! ## One lane step moves the PC only to `pc`, `pc + 1` or a jump target -/

theorem setReg_pc (s : LaneState) (i : BitVec 2) (v : BitVec 8) : (setReg s i v).pc = s.pc := rfl

theorem tgt_eq (inst : BitVec 16) :
    BitVec.extractLsb' 0 6 (BitVec.extractLsb' 0 8 inst) = BitVec.extractLsb' 0 6 inst := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb']

theorem ite_imp {α : Type} {c : Prop} [Decidable c] {a b x : α} {G : Prop}
    (h1 : c → a = x → G) (h2 : ¬c → b = x → G) : (if c then a else b) = x → G := by
  intro h; by_cases hc : c
  · exact h1 hc (by rw [if_pos hc] at h; exact h)
  · exact h2 hc (by rw [if_neg hc] at h; exact h)

/-- **Where the PC can go.** One `stepLane` keeps the PC, advances it by one (never after an
    unconditional `JMP`), or sets it to the target of a `JMP`/`DJNZ`. -/
theorem stepLane_pc (en : Bool) (s : LaneState) (inst : BitVec 16) (inPin evtIn : BitVec 4)
    (hostRx : BitVec 8) (hostRxVld : BitVec 1) (cresp : CodecResp) :
    (stepLane en s inst inPin evtIn hostRx hostRxVld cresp).pc = s.pc ∨
    ((stepLane en s inst inPin evtIn hostRx hostRxVld cresp).pc = s.pc + 1#6 ∧
      isJmpAlways inst = false) ∨
    (isJump inst = true ∧
      (stepLane en s inst inPin evtIn hostRx hostRxVld cresp).pc = jumpTarget inst) := by
  generalize hx : (stepLane en s inst inPin evtIn hostRx hostRxVld cresp).pc = x
  unfold stepLane at hx
  simp only [apply_ite LaneState.pc, setReg_pc, tgt_eq] at hx
  simp only [isJmpAlways, isJump, jumpTarget]
  generalize BitVec.extractLsb' 12 4 inst = op at hx ⊢
  generalize BitVec.extractLsb' 10 2 inst = rd at hx ⊢
  generalize BitVec.extractLsb' 0 6 inst = tgt at hx ⊢
  revert hx
  repeat' (apply ite_imp <;> intro _)
  all_goals intro hx; subst hx
  all_goals first
    | exact Or.inl rfl
    | (refine Or.inr (Or.inl ⟨rfl, ?_⟩); simp_all [Op.JMP, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN,
        Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN, Op.WAITR, Op.EVTOUT, Op.WAITEVT, Op.CODEC, Op.DJNZ]; done)
    | (refine Or.inr (Or.inr ⟨?_, rfl⟩); simp_all; done)

/-! ## Soundness on the lane model -/

theorem romOf_lt (p : List (BitVec 16)) (pc : BitVec 6) (h : pc.toNat < p.length) :
    romOf p pc = p[pc.toNat] := by
  unfold romOf; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem getLast_eq (p : List (BitVec 16)) (h : 0 < p.length) :
    p.getLast?.getD 0#16 = p[p.length - 1] := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl

/-- **The next PC stays in the program.** If the lane is at a PC inside a safe program, every
    PC that one step can produce (`stepLane_pc`) is inside it too. -/
theorem safe_next_pc (p : List (BitVec 16)) (hs : ProgramSafe p) (pc pc' : BitVec 6)
    (hpc : pc.toNat < p.length)
    (h : pc' = pc ∨ (pc' = pc + 1#6 ∧ isJmpAlways (romOf p pc) = false) ∨
      (isJump (romOf p pc) = true ∧ pc' = jumpTarget (romOf p pc))) :
    pc'.toNat < p.length := by
  obtain ⟨hpos, hlen, -, hjmp, hlast⟩ := hs
  rw [romOf_lt p pc hpc] at h
  rcases h with rfl | ⟨rfl, hj⟩ | ⟨hj, rfl⟩
  · exact hpc
  · by_cases he : pc.toNat + 1 < p.length
    · rw [BitVec.toNat_add]; simp; omega
    · have : pc.toNat = p.length - 1 := by omega
      rw [getLast_eq p hpos] at hlast
      simp only [this] at hj
      rw [hj] at hlast; cases hlast
  · exact hjmp _ hpc hj

/-- A safe program's words are all legal. -/
theorem safe_legal (p : List (BitVec 16)) (hs : ProgramSafe p) (pc : BitVec 6)
    (hpc : pc.toNat < p.length) : wordLegal (romOf p pc) = true := by
  rw [romOf_lt p pc hpc]; exact hs.2.2.1 _ hpc

/-- **Soundness of `checkProgram` on the lane model.** A lane running a program that passes the
    check, started at any PC inside the program (reset: PC 0), on any inputs, for any number of
    cycles, keeps its PC inside the program and only ever fetches legal words. -/
theorem safe_pc_in_bounds (p : List (BitVec 16)) (hc : checkProgram p = true)
    (inp : Nat → LaneIn) (s : LaneState) (h0 : s.pc.toNat < p.length) (n : Nat) :
    (runF (romOf p) inp s n).pc.toNat < p.length ∧
      wordLegal (romOf p (runF (romOf p) inp s n).pc) = true := by
  have hs := (checkProgram_iff p).1 hc
  induction n generalizing inp s with
  | zero => exact ⟨h0, safe_legal p hs _ h0⟩
  | succ n ih =>
    rw [runF_succ]
    apply ih
    exact safe_next_pc p hs _ _ h0 (stepLane_pc _ _ _ _ _ _ _ _)

/-- From reset (PC 0). -/
theorem checked_runs_in_bounds (p : List (BitVec 16)) (hc : checkProgram p = true)
    (inp : Nat → LaneIn) (n : Nat) :
    (runF (romOf p) inp {} n).pc.toNat < p.length ∧
      wordLegal (romOf p (runF (romOf p) inp {} n).pc) = true :=
  safe_pc_in_bounds p hc inp {} (by have := ((checkProgram_iff p).1 hc).1; simpa using this) n

/-! ## The chip only runs checked programs -/

/-- The first `n` words of an instruction memory. -/
def progOf (m : IMem) (n : Nat) : List (BitVec 16) := (List.range n).map (fun i => m.getD i 0#16)

theorem progOf_length (m : IMem) (n : Nat) : (progOf m n).length = n := by simp [progOf]

theorem progOf_getElem (m : IMem) (n i : Nat) (h : i < (progOf m n).length) :
    (progOf m n)[i] = m.getD i 0#16 := by simp [progOf]

theorem progOf_succ (m : IMem) (n : Nat) : progOf m (n + 1) = progOf m n ++ [m.getD n 0#16] := by
  simp [progOf, List.range_succ]

theorem progOf_congr (m m' : IMem) (n : Nat) (h : ∀ i, i < n → m.getD i 0#16 = m'.getD i 0#16) :
    progOf m n = progOf m' n := by
  simp only [progOf]; apply List.map_congr_left; intro i hi; simp at hi; exact h i hi

theorem writeIMem_size (m : IMem) (a : BitVec 6) (w : BitVec 16) : (writeIMem m a w).size = m.size := by
  unfold writeIMem; split <;> simp

theorem writeIMem_getD_self (m : IMem) (a : BitVec 6) (w : BitVec 16) (h : a.toNat < m.size) :
    (writeIMem m a w).getD a.toNat 0#16 = w := by
  simp [writeIMem, h, Array.getD]

theorem writeIMem_getD_ne (m : IMem) (a : BitVec 6) (w : BitVec 16) (i : Nat) (h : i ≠ a.toNat) :
    (writeIMem m a w).getD i 0#16 = m.getD i 0#16 := by
  unfold writeIMem; split
  · simp only [Array.getD, Array.size_set]
    split <;> simp [Array.getElem_set, Ne.symm h]
  · rfl

/-- The checker register of one lane describes that lane's instruction memory: with no error it
    is the fold of `ckStep` over the first `cnt` words. -/
def CkMatches (m : IMem) (ck : CkState) : Prop :=
  ck.err = 0#1 → ck.cnt.toNat ≤ 64 ∧ ckFeed {} 0 (progOf m ck.cnt.toNat) = ck

theorem ckMatches_empty (m : IMem) : CkMatches m {} := fun _ => ⟨by decide, rfl⟩

theorem ckMatches_write (m : IMem) (ck : CkState) (a : BitVec 6) (w : BitVec 16)
    (hsz : m.size = 64) (hM : CkMatches m ck) : CkMatches (writeIMem m a w) (ckStep ck a w) := by
  intro he'
  have haL : a.toNat < m.size := by rw [hsz]; exact a.isLt
  by_cases ha : a = 0#6
  · subst ha
    rw [ckStep_zero] at he' ⊢
    have hw : wordLegal w = true := by
      cases hw : wordLegal w
      · simp [ckStep, hw] at he'
      · rfl
    have hc : (ckStep {} 0#6 w).cnt = 1#7 := by simp [ckStep, hw]
    rw [hc]
    refine ⟨by decide, ?_⟩
    show ckFeed {} 0 (progOf (writeIMem m 0#6 w) 1) = _
    rw [show progOf (writeIMem m 0#6 w) 1 = [w] by
      simp only [progOf, List.range_one, List.map_cons, List.map_nil]
      have := writeIMem_getD_self m 0#6 w haL
      simp only [show (0#6 : BitVec 6).toNat = 0 from rfl] at this
      rw [this]]
    rfl
  · rw [ckStep_ne _ _ _ ha] at he'
    have he0 : ck.err = 0#1 := by
      rcases bit1_cases ck.err with h | h
      · exact h
      · simp [h] at he'
    have hok : ((0#1 ++ a) == ck.cnt && wordLegal w) = true := by
      cases hk : ((0#1 ++ a) == ck.cnt && wordLegal w)
      · simp only [he0, hk] at he'; simp at he'
      · rfl
    obtain ⟨hle, hfeed⟩ := hM he0
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨hcnt, hw⟩ := hok
    have hn : ck.cnt.toNat = a.toNat := by rw [← hcnt, toNat_zero_append6]
    have hc' : (ckStep ck a w).cnt = ck.cnt + 1#7 := by
      rw [ckStep_ne _ _ _ ha]; simp [he0, hcnt, hw]
    have hc'n : (ckStep ck a w).cnt.toNat = a.toNat + 1 := by
      rw [hc', BitVec.toNat_add, hn]; simp; have := a.isLt; omega
    rw [hc'n]
    refine ⟨by have := a.isLt; omega, ?_⟩
    rw [progOf_succ, writeIMem_getD_self _ _ _ haL,
      progOf_congr (writeIMem m a w) m a.toNat
        (fun i hi => writeIMem_getD_ne _ _ _ _ (by omega)),
      ckFeed_snoc, ← hn, hfeed, progOf_length, Nat.zero_add, hn]
    simp

/-- A verified checker register certifies the words it covers. -/
theorem verified_checks (m : IMem) (ck : CkState) (hM : CkMatches m ck) (hv : ckVerified ck = true) :
    checkProgram (progOf m ck.cnt.toNat) = true := by
  have he : ck.err = 0#1 := by
    simp only [ckVerified, Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.1
  obtain ⟨hle, hfeed⟩ := hM he
  simp [checkProgram, progOf_length, hle, hfeed, hv]

theorem verified_cnt_pos (ck : CkState) (hv : ckVerified ck = true) : 0 < ck.cnt.toNat := by
  simp only [ckVerified, Bool.and_eq_true, BitVec.ult, decide_eq_true_eq, toNat_zero_append6] at hv
  omega

/-- One lane's part of the invariant. -/
def LaneSafe (en byp : Bool) (l : LaneState) (m : IMem) (ck : CkState) : Prop :=
  m.size = 64 ∧ CkMatches m ck ∧
    (en = true → byp = false → ckVerified ck = true ∧ l.pc.toNat < ck.cnt.toNat)

theorem laneSafe_weaken {en byp en' byp' : Bool} {l : LaneState} {m : IMem} {ck : CkState}
    (hS : LaneSafe en byp l m ck) (h : en' = true → byp' = false → en = true ∧ byp = false) :
    LaneSafe en' byp' l m ck :=
  ⟨hS.1, hS.2.1, fun he hb => let ⟨a, b⟩ := h he hb; hS.2.2 a b⟩

theorem laneSafe_write {en byp en' : Bool} {l : LaneState} {m : IMem} {ck : CkState}
    (hS : LaneSafe en byp l m ck) (a : BitVec 6) (w : BitVec 16) (hen : en' = false) :
    LaneSafe en' byp l (writeIMem m a w) (ckStep ck a w) :=
  ⟨by rw [writeIMem_size]; exact hS.1, ckMatches_write m ck a w hS.1 hS.2.1,
    fun he => by rw [hen] at he; cases he⟩

theorem laneSafe_allow {en byp en' : Bool} {l : LaneState} {m : IMem} {ck : CkState}
    (hS : LaneSafe en byp l m ck) (h : en' = true → ckAllow ck l.pc byp = true) :
    LaneSafe en' byp l m ck := by
  refine ⟨hS.1, hS.2.1, fun he hb => ?_⟩
  have := h he
  simp only [ckAllow, hb, Bool.false_or, Bool.and_eq_true, BitVec.ult, decide_eq_true_eq,
    toNat_zero_append6] at this
  exact this

theorem laneSafe_reset {en byp : Bool} {l : LaneState} {m : IMem} {ck : CkState}
    (hS : LaneSafe en byp l m ck) : LaneSafe en byp {} m ck :=
  ⟨hS.1, hS.2.1, fun he hb => ⟨(hS.2.2 he hb).1, verified_cnt_pos ck (hS.2.2 he hb).1⟩⟩

/-- An enabled lane steps inside its checked program. -/
theorem laneSafe_step {en byp en' : Bool} {l : LaneState} {m : IMem} {ck : CkState}
    (hS : LaneSafe en byp l m ck) (hen : en' = true → en = true) (inPin evtIn : BitVec 4)
    (hostRx : BitVec 8) (hostRxVld : BitVec 1) (cresp : CodecResp) :
    LaneSafe en byp (stepLane en' l (readIMem m l.pc) inPin evtIn hostRx hostRxVld cresp) m ck := by
  refine ⟨hS.1, hS.2.1, fun he hb => ⟨(hS.2.2 he hb).1, ?_⟩⟩
  obtain ⟨hv, hpc⟩ := hS.2.2 he hb
  have hc := verified_checks m ck hS.2.1 hv
  have hs := (checkProgram_iff _).1 hc
  have hlen := progOf_length m ck.cnt.toNat
  have hrom : readIMem m l.pc = romOf (progOf m ck.cnt.toNat) l.pc := by
    rw [romOf_lt _ _ (by rw [hlen]; exact hpc), progOf_getElem]; rfl
  rw [hrom]
  have := safe_next_pc _ hs l.pc _ (by rw [hlen]; exact hpc)
    (stepLane_pc en' l (romOf (progOf m ck.cnt.toNat) l.pc) inPin evtIn hostRx hostRxVld cresp)
  rwa [hlen] at this

/-- The lane-enable bit the chip uses for lane `k` (`stepChip`'s `en_k` in run mode). -/
def enBit (x : BitVec 4) (k : Nat) : Bool := BitVec.extractLsb' k 1 x == 1#1

theorem enBit_eq (x : BitVec 4) (k : Nat) : enBit x k = x.getLsbD k := by
  unfold enBit
  rcases bit1_cases (BitVec.extractLsb' k 1 x) with h | h
  · have := congrArg (fun v => v.getLsbD 0) h
    simp [BitVec.getLsbD_extractLsb'] at this
    rw [h, this]; rfl
  · have := congrArg (fun v => v.getLsbD 0) h
    simp [BitVec.getLsbD_extractLsb'] at this
    rw [h, this]; rfl

theorem enBit_and (x y : BitVec 4) (k : Nat) : enBit (x &&& y) k = (enBit x k && enBit y k) := by
  simp [enBit_eq, BitVec.getLsbD_and]

theorem enBit_and_not (x y : BitVec 4) (k : Nat) (hk : k < 4) :
    enBit (x &&& ~~~y) k = (enBit x k && !enBit y k) := by
  simp [enBit_eq, BitVec.getLsbD_and, BitVec.getLsbD_not, hk]

theorem enBit_allow (b3 b2 b1 b0 : Bool) :
    enBit ((if b3 then 1#1 else 0#1) ++ ((if b2 then 1#1 else 0#1) ++
      ((if b1 then 1#1 else 0#1) ++ (if b0 then 1#1 else 0#1)))) 0 = b0 ∧
    enBit ((if b3 then 1#1 else 0#1) ++ ((if b2 then 1#1 else 0#1) ++
      ((if b1 then 1#1 else 0#1) ++ (if b0 then 1#1 else 0#1)))) 1 = b1 ∧
    enBit ((if b3 then 1#1 else 0#1) ++ ((if b2 then 1#1 else 0#1) ++
      ((if b1 then 1#1 else 0#1) ++ (if b0 then 1#1 else 0#1)))) 2 = b2 ∧
    enBit ((if b3 then 1#1 else 0#1) ++ ((if b2 then 1#1 else 0#1) ++
      ((if b1 then 1#1 else 0#1) ++ (if b0 then 1#1 else 0#1)))) 3 = b3 := by
  cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide

/-- **The chip invariant.** Every lane's checker register describes its instruction memory, and
    a lane that is enabled while the debug override is off has a verified program and a PC inside
    it. -/
structure ChipSafe (s : ChipState) : Prop where
  l0 : LaneSafe (enBit s.laneEn 0) s.bypass s.lane0 s.imem0 s.ck0
  l1 : LaneSafe (enBit s.laneEn 1) s.bypass s.lane1 s.imem1 s.ck1
  l2 : LaneSafe (enBit s.laneEn 2) s.bypass s.lane2 s.imem2 s.ck2
  l3 : LaneSafe (enBit s.laneEn 3) s.bypass s.lane3 s.imem3 s.ck3

theorem chipSafe_init : ChipSafe {} := by
  have h : ∀ k, LaneSafe (enBit 0#4 k) false {} emptyIMem {} := fun k =>
    ⟨by simp [emptyIMem], ckMatches_empty _, fun he => by simp [enBit_eq] at he⟩
  exact ⟨h 0, h 1, h 2, h 3⟩

theorem lane_cases (j : BitVec 2) : j = 0#2 ∨ j = 1#2 ∨ j = 2#2 ∨ j = 3#2 := by bv_omega

theorem chipSafe_apply (s : ChipState) (hS : ChipSafe s) (w : BitVec 32) :
    ChipSafe (applyHostCmd s w) := by
  unfold applyHostCmd
  generalize BitVec.extractLsb' 28 4 w = cmd
  by_cases h1 : (cmd == 0x1#4) = true
  · simp only [h1, ↓reduceIte]
    have hb : ∀ j k, k < 4 → j.toNat = k →
        enBit (s.laneEn &&& ~~~(laneBit j)) k = false := by
      intro j k hk hj
      rw [enBit_and_not _ _ _ hk]
      have hc : enBit (laneBit j) k = true := by
        rcases lane_cases j with rfl | rfl | rfl | rfl <;> subst hj <;> decide
      simp [hc]
    have hm : ∀ j k, k < 4 → enBit (s.laneEn &&& ~~~(laneBit j)) k = true → enBit s.laneEn k = true := by
      intro j k hk h; rw [enBit_and_not _ _ _ hk] at h; simp at h; exact h.1
    generalize BitVec.extractLsb' 24 2 w = j at hb hm ⊢
    rcases lane_cases j with rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true] <;>
      first
        | exact laneSafe_write hS.l0 _ _ (hb _ 0 (by omega) rfl)
        | exact laneSafe_write hS.l1 _ _ (hb _ 1 (by omega) rfl)
        | exact laneSafe_write hS.l2 _ _ (hb _ 2 (by omega) rfl)
        | exact laneSafe_write hS.l3 _ _ (hb _ 3 (by omega) rfl)
        | exact laneSafe_weaken hS.l0 (fun he hb' => ⟨hm _ 0 (by omega) he, hb'⟩)
        | exact laneSafe_weaken hS.l1 (fun he hb' => ⟨hm _ 1 (by omega) he, hb'⟩)
        | exact laneSafe_weaken hS.l2 (fun he hb' => ⟨hm _ 2 (by omega) he, hb'⟩)
        | exact laneSafe_weaken hS.l3 (fun he hb' => ⟨hm _ 3 (by omega) he, hb'⟩)
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (cmd == 0x2#4) = true
  · simp only [h2, ↓reduceIte]
    obtain ⟨a0, a1, a2, a3⟩ := enBit_allow (ckAllow s.ck3 s.lane3.pc s.bypass)
      (ckAllow s.ck2 s.lane2.pc s.bypass) (ckAllow s.ck1 s.lane1.pc s.bypass)
      (ckAllow s.ck0 s.lane0.pc s.bypass)
    refine ⟨laneSafe_allow hS.l0 ?_, laneSafe_allow hS.l1 ?_, laneSafe_allow hS.l2 ?_,
      laneSafe_allow hS.l3 ?_⟩ <;>
      intro he <;> simp only [enBit_and, allowMask, Bool.and_eq_true] at he
    · show ckAllow s.ck0 s.lane0.pc s.bypass = true
      rw [← a0]; exact he.2
    · show ckAllow s.ck1 s.lane1.pc s.bypass = true
      rw [← a1]; exact he.2
    · show ckAllow s.ck2 s.lane2.pc s.bypass = true
      rw [← a2]; exact he.2
    · show ckAllow s.ck3 s.lane3.pc s.bypass = true
      rw [← a3]; exact he.2
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (cmd == 0x3#4) = true
  · simp only [h3, ↓reduceIte]; exact ⟨hS.l0, hS.l1, hS.l2, hS.l3⟩
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : (cmd == 0x4#4) = true
  · simp only [h4, ↓reduceIte]; exact ⟨hS.l0, hS.l1, hS.l2, hS.l3⟩
  simp only [h4, Bool.false_eq_true, ↓reduceIte]
  by_cases h6 : (cmd == 0x6#4) = true
  · simp only [h6, ↓reduceIte]
    exact ⟨laneSafe_reset hS.l0, laneSafe_reset hS.l1, laneSafe_reset hS.l2, laneSafe_reset hS.l3⟩
  simp only [h6, Bool.false_eq_true, ↓reduceIte]
  by_cases h7 : (cmd == 0x7#4) = true
  · simp only [h7, ↓reduceIte]; exact ⟨hS.l0, hS.l1, hS.l2, hS.l3⟩
  simp only [h7, Bool.false_eq_true, ↓reduceIte]
  by_cases h8 : (cmd == 0x8#4) = true
  · simp only [h8, ↓reduceIte]; exact ⟨hS.l0, hS.l1, hS.l2, hS.l3⟩
  simp only [h8, Bool.false_eq_true, ↓reduceIte]
  by_cases h9 : (cmd == 0xA#4) = true
  · simp only [h9, ↓reduceIte]
    have hb : ∀ b, (s.bypass || b) = false → s.bypass = false := by
      intro b h; cases hs : s.bypass <;> simp_all
    exact ⟨laneSafe_weaken hS.l0 (fun he hb' => ⟨he, hb _ hb'⟩),
      laneSafe_weaken hS.l1 (fun he hb' => ⟨he, hb _ hb'⟩),
      laneSafe_weaken hS.l2 (fun he hb' => ⟨he, hb _ hb'⟩),
      laneSafe_weaken hS.l3 (fun he hb' => ⟨he, hb _ hb'⟩)⟩
  simp only [h9, Bool.false_eq_true, ↓reduceIte]
  exact hS

/-- **One chip cycle preserves the invariant**, in configuration mode (host commands) and in run
    mode (lanes step). -/
theorem chipSafe_step (s : ChipState) (hS : ChipSafe s) (ui uio : BitVec 8) :
    ChipSafe (stepChip s true ui uio) := by
  cases hc : Sig.cfgMode ui
  · rw [stepChip_run s ui uio hc]
    have hen : ∀ k, Sig.en s ui k = true → enBit s.laneEn k = true := by
      intro k h; simp only [Sig.en, Bool.and_eq_true] at h; exact h.2
    exact ⟨laneSafe_step hS.l0 (hen 0) _ _ _ _ _, laneSafe_step hS.l1 (hen 1) _ _ _ _ _,
      laneSafe_step hS.l2 (hen 2) _ _ _ _ _, laneSafe_step hS.l3 (hen 3) _ _ _ _ _⟩
  · rw [stepChip_cfg s ui uio hc]
    have h1 : ChipSafe (if Sig.wordDone s ui then applyHostCmd s (Sig.shifted s ui) else s) := by
      split
      · exact chipSafe_apply s hS _
      · exact hS
    exact ⟨h1.l0, h1.l1, h1.l2, h1.l3⟩

/-- The invariant holds from reset on every input stream. -/
theorem chip_safe_run (ins : List (BitVec 8 × BitVec 8)) : ChipSafe (specRun {} ins) := by
  suffices h : ∀ s, ChipSafe s → ChipSafe (specRun s ins) from h {} chipSafe_init
  induction ins with
  | nil => intro s h; exact h
  | cons x rest ih =>
    intro s h; obtain ⟨ui, uio⟩ := x
    exact ih _ (chipSafe_step s h ui uio)

/-! ### Per-lane views and the headline theorems -/

def laneOf (s : ChipState) : Fin 4 → LaneState
  | 0 => s.lane0 | 1 => s.lane1 | 2 => s.lane2 | 3 => s.lane3
def imemOf (s : ChipState) : Fin 4 → IMem
  | 0 => s.imem0 | 1 => s.imem1 | 2 => s.imem2 | 3 => s.imem3
def ckOf (s : ChipState) : Fin 4 → CkState
  | 0 => s.ck0 | 1 => s.ck1 | 2 => s.ck2 | 3 => s.ck3

/-- The program the checker of lane `k` has accepted: the first `cnt` words of its memory. -/
def loadedProgram (s : ChipState) (k : Fin 4) : List (BitVec 16) :=
  progOf (imemOf s k) (ckOf s k).cnt.toNat

theorem chipSafe_lane (s : ChipState) (hS : ChipSafe s) (k : Fin 4) :
    LaneSafe (enBit s.laneEn k.val) s.bypass (laneOf s k) (imemOf s k) (ckOf s k) := by
  match k with
  | 0 => exact hS.l0
  | 1 => exact hS.l1
  | 2 => exact hS.l2
  | 3 => exact hS.l3

/-- **The chip only runs checked programs.** From reset, after any input stream, with the debug
    override off: if lane `k` is enabled, the words its checker accepted (`loadedProgram`) pass
    `checkProgram`, hence are `ProgramSafe`, and the lane's PC is inside them. The instruction the
    lane executes next is that program's word at the PC, which is legal. -/
theorem chip_runs_only_checked (ins : List (BitVec 8 × BitVec 8)) (k : Fin 4)
    (hb : (specRun {} ins).bypass = false) (he : enBit (specRun {} ins).laneEn k.val = true) :
    checkProgram (loadedProgram (specRun {} ins) k) = true ∧
      ProgramSafe (loadedProgram (specRun {} ins) k) ∧
      (laneOf (specRun {} ins) k).pc.toNat < (loadedProgram (specRun {} ins) k).length ∧
      readIMem (imemOf (specRun {} ins) k) (laneOf (specRun {} ins) k).pc =
        romOf (loadedProgram (specRun {} ins) k) (laneOf (specRun {} ins) k).pc ∧
      wordLegal (readIMem (imemOf (specRun {} ins) k) (laneOf (specRun {} ins) k).pc) = true := by
  have hL := chipSafe_lane _ (chip_safe_run ins) k
  obtain ⟨hv, hpc⟩ := hL.2.2 he hb
  have hc := verified_checks _ _ hL.2.1 hv
  have hs := (checkProgram_iff _).1 hc
  have hlen := progOf_length (imemOf (specRun {} ins) k) (ckOf (specRun {} ins) k).cnt.toNat
  have hpc' : (laneOf (specRun {} ins) k).pc.toNat < (loadedProgram (specRun {} ins) k).length := by
    unfold loadedProgram; rw [hlen]; exact hpc
  have hrom : readIMem (imemOf (specRun {} ins) k) (laneOf (specRun {} ins) k).pc =
      romOf (loadedProgram (specRun {} ins) k) (laneOf (specRun {} ins) k).pc := by
    rw [romOf_lt _ _ hpc']; unfold loadedProgram; rw [progOf_getElem]; rfl
  exact ⟨hc, hs, hpc', hrom, by rw [hrom]; exact safe_legal _ hs _ hpc'⟩

/-- **A rejected lane stays idle.** With the debug override off, a lane whose checker has not
    verified its program is never enabled, so `stepChip` never steps it. -/
theorem chip_rejected_lane_idle (ins : List (BitVec 8 × BitVec 8)) (k : Fin 4)
    (hb : (specRun {} ins).bypass = false) (hv : ckVerified (ckOf (specRun {} ins) k) = false) :
    enBit (specRun {} ins).laneEn k.val = false := by
  have hL := chipSafe_lane _ (chip_safe_run ins) k
  cases he : enBit (specRun {} ins).laneEn k.val
  · rfl
  · have := (hL.2.2 he hb).1; rw [hv] at this; cases this

/-! ## The same on the RTL, through `chip_refines` -/

/-- The RTL register names of lane `k`. -/
def laneReg : Fin 4 → String | 0 => "lane0_st" | 1 => "lane1_st" | 2 => "lane2_st" | 3 => "lane3_st"
def ckReg : Fin 4 → String | 0 => "ck0_st" | 1 => "ck1_st" | 2 => "ck2_st" | 3 => "ck3_st"
def imemName : Fin 4 → String | 0 => "imem0" | 1 => "imem1" | 2 => "imem2" | 3 => "imem3"

/-- The words of the RTL instruction memory of lane `k` covered by its checker register. -/
def rtlProgram (m : ModState) (k : Fin 4) : List (BitVec 16) :=
  (List.range (unpackCk (m.regs.bvs 21 (ckReg k))).cnt.toNat).map
    (fun i => BitVec.ofNat 16 ((m.mems (imemName k)).data i))

theorem rel_lane (s : ChipState) (m : ModState) (hR : Rel s m) (k : Fin 4) :
    m.regs.bvs 72 (laneReg k) = packLane (laneOf s k) ∧
    m.regs.bvs 21 (ckReg k) = packCk (ckOf s k) ∧
    (imemOf s k).size = 64 ∧
    (∀ a, a < 64 → (m.mems (imemName k)).data a = (readIMem (imemOf s k) (BitVec.ofNat 6 a)).toNat) := by
  match k with
  | 0 => exact ⟨hR.lane0, hR.ck0, hR.size0, hR.imem0⟩
  | 1 => exact ⟨hR.lane1, hR.ck1, hR.size1, hR.imem1⟩
  | 2 => exact ⟨hR.lane2, hR.ck2, hR.size2, hR.imem2⟩
  | 3 => exact ⟨hR.lane3, hR.ck3, hR.size3, hR.imem3⟩

theorem rtlProgram_eq (s : ChipState) (m : ModState) (hR : Rel s m) (k : Fin 4)
    (hle : (ckOf s k).cnt.toNat ≤ 64) : rtlProgram m k = loadedProgram s k := by
  obtain ⟨-, hck, -, hmem⟩ := rel_lane s m hR k
  unfold rtlProgram loadedProgram progOf
  rw [hck, unpackCk_packCk]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  rw [hmem i (by omega)]
  simp only [readIMem, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- **The RTL checker computes `checkProgram`.** On the `PlumbCore` RTL, from reset, after any
    input stream: lane `k`'s checker register, while it has recorded no error, is exactly the fold
    of `ckStep` over the words in the RTL instruction memory it covers, so its `verified` bit is
    `checkProgram` of those words. -/
theorem rtl_checker_matches (ins : List (BitVec 8 × BitVec 8)) (k : Fin 4)
    (he : (unpackCk ((rtlRun (initDesignState plumbDesign) ins).regs.bvs 21 (ckReg k))).err = 0#1) :
    unpackCk ((rtlRun (initDesignState plumbDesign) ins).regs.bvs 21 (ckReg k)) =
        ckFeed {} 0 (rtlProgram (rtlRun (initDesignState plumbDesign) ins) k) ∧
      ckVerified (unpackCk ((rtlRun (initDesignState plumbDesign) ins).regs.bvs 21 (ckReg k))) =
        checkProgram (rtlProgram (rtlRun (initDesignState plumbDesign) ins) k) := by
  have hR := run_rel init_rel ins
  have hL := chipSafe_lane _ (chip_safe_run ins) k
  obtain ⟨-, hck, -, -⟩ := rel_lane _ _ hR k
  rw [hck, unpackCk_packCk] at he ⊢
  obtain ⟨hle, hfeed⟩ := hL.2.1 he
  rw [rtlProgram_eq _ _ hR k hle]
  unfold loadedProgram
  refine ⟨hfeed.symm, ?_⟩
  simp [checkProgram, progOf_length, hle, hfeed]

/-- **The RTL only runs checked programs.** On the `PlumbCore` RTL, from reset, after any input
    stream, with the `bypass` register clear: if bit `k` of `lane_en` is set (the lane steps on the
    next run-mode cycle), the words of lane `k`'s instruction memory covered by its checker pass
    `checkProgram`, the lane's PC is inside them, and the word the lane fetches is legal. -/
theorem rtl_runs_only_checked (ins : List (BitVec 8 × BitVec 8)) (k : Fin 4)
    (hb : (rtlRun (initDesignState plumbDesign) ins).regs.bits "bypass" = false)
    (he : enBit ((rtlRun (initDesignState plumbDesign) ins).regs.bvs 4 "lane_en") k.val = true) :
    checkProgram (rtlProgram (rtlRun (initDesignState plumbDesign) ins) k) = true ∧
      (unpackLane ((rtlRun (initDesignState plumbDesign) ins).regs.bvs 72 (laneReg k))).pc.toNat <
        (rtlProgram (rtlRun (initDesignState plumbDesign) ins) k).length ∧
      wordLegal (BitVec.ofNat 16 (((rtlRun (initDesignState plumbDesign) ins).mems (imemName k)).data
        (unpackLane ((rtlRun (initDesignState plumbDesign) ins).regs.bvs 72 (laneReg k))).pc.toNat)) =
        true := by
  have hR := run_rel init_rel ins
  rw [hR.bypass] at hb
  rw [hR.laneEn] at he
  obtain ⟨hc, -, hpc, -, hleg⟩ := chip_runs_only_checked ins k hb he
  have hL := chipSafe_lane _ (chip_safe_run ins) k
  obtain ⟨hv, -⟩ := hL.2.2 he hb
  have he0 : (ckOf (specRun {} ins) k).err = 0#1 := by
    simp only [ckVerified, Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.1
  obtain ⟨hle, -⟩ := hL.2.1 he0
  obtain ⟨hlane, -, -, hmem⟩ := rel_lane _ _ hR k
  rw [rtlProgram_eq _ _ hR k hle, hlane, unpackLane_packLane]
  refine ⟨hc, hpc, ?_⟩
  rw [hmem _ (by have := (laneOf (specRun {} ins) k).pc.isLt; omega)]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat]
  exact hleg

/-- **A rejected lane stays idle on the RTL.** With `bypass` clear, a lane whose checker register
    is not `verified` has its `lane_en` bit clear. -/
theorem rtl_rejected_lane_idle (ins : List (BitVec 8 × BitVec 8)) (k : Fin 4)
    (hb : (rtlRun (initDesignState plumbDesign) ins).regs.bits "bypass" = false)
    (hv : ckVerified (unpackCk ((rtlRun (initDesignState plumbDesign) ins).regs.bvs 21 (ckReg k))) = false) :
    enBit ((rtlRun (initDesignState plumbDesign) ins).regs.bvs 4 "lane_en") k.val = false := by
  have hR := run_rel init_rel ins
  obtain ⟨-, hck, -, -⟩ := rel_lane _ _ hR k
  rw [hR.bypass] at hb
  rw [hck, unpackCk_packCk] at hv
  rw [hR.laneEn]
  exact chip_rejected_lane_idle ins k hb hv

end Plumb.Proofs.Verifier
