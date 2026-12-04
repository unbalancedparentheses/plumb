import Plumb.Spec.EthTx
import Plumb.Proofs.BitLemmas

/-!
# 10BASE-T serializer: bit timing (`Plumb.Proofs.EthTxTiming`)

What the serializer (`Plumb.Spec.EthTx`) does on the wire, proved on its spec and lifted to the
chip and the RTL in `Plumb.Proofs.RtlEthTx`. Everything here is kernel-checked: no `bv_decide`.

`EthF` views the 83-bit register as its ten fields; `unpackF` / `packF` convert, and
`ethTxStep_run` says that in run mode, with no SPI command committing and the block enabled, one
step of the register is `stepF` on the fields (`stepF` is `ethTxStep`'s running branch with the
fields named).

**Bit cell** (`bit_cell`). Take the block at the start of a bit of the preamble, data or FCS
(`BitStart`: enabled, phase 1, 2 or 3, first half, counter `h1 - 1`), with `h1, h2 ≥ 1`. Then, whatever
the lanes feed it on each cycle:
* for the first `h1` cycles the block drives its pins and TX+ is `~b`, where `b` is the bit
  (`sh[0]`);
* for the next `h2` cycles it drives its pins and TX+ is `b`;
* after `h1 + h2` cycles it is at the start of the next bit (`BitStart` again) or in TP_IDL
  (phase 4), and its configuration is unchanged.
So every bit lasts exactly `h1 + h2` cycles with its mid-bit edge after `h1`; with the shipped
configuration `(h1, h2) = (3, 2)` that is 5 cycles, 100 ns at 50 MHz: 10 Mbit/s (`bit_cell_10M`).
A frame starts at a bit boundary (`start_bitStart`): the first byte from a lane starts the
preamble `0x55` at `BitStart`.
-/

namespace Plumb.Proofs.EthTx

open Plumb.Spec

/-- The serializer register as its fields. -/
structure EthF where
  cfg   : BitVec 18
  phase : BitVec 3
  hold  : BitVec 8
  holdV : BitVec 1
  sh    : BitVec 8
  bitIx : BitVec 3
  byteN : BitVec 4
  half  : BitVec 1
  cnt   : BitVec 5
  crc   : BitVec 32

def unpackF (st : BitVec 83) : EthF :=
  { cfg := BitVec.extractLsb' 0 18 st, phase := BitVec.extractLsb' 18 3 st,
    hold := BitVec.extractLsb' 21 8 st, holdV := BitVec.extractLsb' 29 1 st,
    sh := BitVec.extractLsb' 30 8 st, bitIx := BitVec.extractLsb' 38 3 st,
    byteN := BitVec.extractLsb' 41 4 st, half := BitVec.extractLsb' 45 1 st,
    cnt := BitVec.extractLsb' 46 5 st, crc := BitVec.extractLsb' 51 32 st }

def packF (f : EthF) : BitVec 83 :=
  f.crc ++ (f.cnt ++ (f.half ++ (f.byteN ++ (f.bitIx ++ (f.sh ++ (f.holdV ++ (f.hold ++
    (f.phase ++ f.cfg))))))))

/-- Configuration fields. -/
def EthF.en (f : EthF) : Bool := BitVec.extractLsb' 0 1 f.cfg == 1#1
def EthF.h1 (f : EthF) : BitVec 5 := BitVec.extractLsb' 8 5 f.cfg
def EthF.h2 (f : EthF) : BitVec 5 := BitVec.extractLsb' 13 5 f.cfg

/-- What the lanes present to the block on one cycle. -/
structure EthIn where
  laneEn : BitVec 4
  vld    : BitVec 4
  d0 : BitVec 8
  d1 : BitVec 8
  d2 : BitVec 8
  d3 : BitVec 8

/-- `ethTxStep`'s running branch on the fields (same text, fields named). -/
def stepF (f : EthF) (i : EthIn) : EthF :=
  let cfg   := f.cfg
  let phase := f.phase
  let hold  := f.hold
  let holdV := f.holdV
  let sh    := f.sh
  let bitIx := f.bitIx
  let byteN := f.byteN
  let half  := f.half
  let cnt   := f.cnt
  let crc   := f.crc
  let fcsEn := BitVec.extractLsb' 1 1 cfg == 1#1
  let mask  := BitVec.extractLsb' 2 4 cfg
  let h1    := BitVec.extractLsb' 8 5 cfg
  let h2    := BitVec.extractLsb' 13 5 cfg
  let p     := mask &&& i.laneEn &&& i.vld
  let push  := !(p == 0#4)
  let pd    :=
    if BitVec.extractLsb' 0 1 p == 1#1 then i.d0
    else if BitVec.extractLsb' 1 1 p == 1#1 then i.d1
    else if BitVec.extractLsb' 2 1 p == 1#1 then i.d2
    else i.d3
  let idle    := phase == 0#3
  let isPre   := phase == 1#3
  let isData  := phase == 2#3
  let isFcs   := phase == 3#3
  let isIdl   := phase == 4#3
  let tick    := cnt == 0#5
  let endBit  := !idle && tick && half == 1#1 && !isIdl
  let endByte := endBit && bitIx == 7#3
  let crc1    := if endBit && isData then ethCrcStep crc (BitVec.extractLsb' 0 1 sh) else crc
  let shr     := 0#1 ++ BitVec.extractLsb' 1 7 sh
  let preDone  := isPre && byteN == 7#4
  let wantData := isData || preDone
  let consume  := endByte && wantData && holdV == 1#1
  let dataEnd  := endByte && wantData && holdV == 0#1
  let fcsNext  := isFcs && !(byteN == 3#4)
  let fcsEnd   := endByte && isFcs && byteN == 3#4
  let idlDone  := isIdl && tick && byteN == 4#4
  let gapDone  := endByte && phase == 5#3 && byteN == 11#4
  let start    := idle && holdV == 1#1
  let loadFcs  := (dataEnd && fcsEn) || (endByte && fcsNext)
  let phase' :=
    if start then 1#3
    else if consume then 2#3
    else if dataEnd && fcsEn then 3#3
    else if dataEnd || fcsEnd then 4#3
    else if idlDone then 5#3
    else if gapDone then 0#3
    else phase
  let sh' :=
    if start then 0x55#8
    else if endByte then
      (if isPre && byteN == 6#4 then 0xD5#8
       else if isPre && !(byteN == 7#4) then 0x55#8
       else if consume then hold
       else if loadFcs then ~~~(BitVec.extractLsb' 0 8 crc1)
       else shr)
    else if endBit then shr
    else sh
  let crc' :=
    if start then 0xFFFFFFFF#32
    else if loadFcs then 0#8 ++ BitVec.extractLsb' 8 24 crc1
    else crc1
  let bitIx' :=
    if start || idlDone then 0#3
    else if endBit then bitIx + 1#3
    else bitIx
  let byteN' :=
    if start || dataEnd || fcsEnd || consume || idlDone then 0#4
    else if endByte then byteN + 1#4
    else if isIdl && tick then byteN + 1#4
    else byteN
  let half' :=
    if start || idlDone then 0#1
    else if !idle && tick then ~~~half
    else half
  let cnt' :=
    if start || idlDone then h1 - 1#5
    else if !idle && tick then (if half == 0#1 then h2 - 1#5 else h1 - 1#5)
    else if !idle then cnt - 1#5
    else cnt
  let accept := push && (holdV == 0#1 || consume)
  let hold'  := if accept then pd else hold
  let holdV' := if accept then 1#1 else if consume then 0#1 else holdV
  { cfg := cfg, phase := phase', hold := hold', holdV := holdV', sh := sh', bitIx := bitIx',
    byteN := byteN', half := half', cnt := cnt', crc := crc' }

/-! ## Register = fields -/

theorem unpackF_packF (f : EthF) : unpackF (packF f) = f := by
  obtain ⟨c, p, h, hv, s, bi, bn, hf, cn, cr⟩ := f
  simp only [unpackF, packF, EthF.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> plumb_bv_bits

/-- **The register in run mode.** With no SPI command committing and the block enabled, one
    step of the register is `stepF` on its fields. -/
theorem ethTxStep_run (st : BitVec 83) (c : BitVec 18) (i : EthIn) (hen : (unpackF st).en = true) :
    unpackF (ethTxStep st true false c false i.laneEn i.vld i.d0 i.d1 i.d2 i.d3) =
      stepF (unpackF st) i := by
  simp only [EthF.en, unpackF] at hen
  have h : ethTxStep st true false c false i.laneEn i.vld i.d0 i.d1 i.d2 i.d3 =
      packF (stepF (unpackF st) i) := by
    simp only [ethTxStep, hen, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or]
    rfl
  rw [h, unpackF_packF]

/-- In run mode the configuration never changes (only SPI command `0x9` writes it). -/
theorem ethTxStep_run_cfg (st : BitVec 83) (c : BitVec 18) (i : EthIn) :
    (unpackF (ethTxStep st true false c false i.laneEn i.vld i.d0 i.d1 i.d2 i.d3)).cfg =
      (unpackF st).cfg := by
  by_cases hen : (unpackF st).en = true
  · rw [ethTxStep_run st c i hen]; rfl
  · simp only [EthF.en, unpackF, Bool.not_eq_true] at hen
    simp only [unpackF, ethTxStep, hen, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.or_true]
    plumb_bv_bits

/-! ## Pins -/

/-- TX+ on the fields (`ethTxLine`). -/
def lineF (f : EthF) : BitVec 1 :=
  if f.phase == 4#3 then 1#1
  else if f.half == 0#1 then ~~~(BitVec.extractLsb' 0 1 f.sh)
  else BitVec.extractLsb' 0 1 f.sh

/-- The block drives its pins (`ethTxActive`). -/
def activeF (f : EthF) : Bool := f.en && !(f.phase == 0#3) && !(f.phase == 5#3)

theorem ethTxLine_eq (st : BitVec 83) : ethTxLine st = lineF (unpackF st) := by
  have h : BitVec.extractLsb' 30 1 st = BitVec.extractLsb' 0 1 (BitVec.extractLsb' 30 8 st) := by
    plumb_bv_bits
  simp only [ethTxLine, lineF, unpackF, h]

theorem ethTxActive_eq (st : BitVec 83) : ethTxActive st = activeF (unpackF st) := by
  have h : BitVec.extractLsb' 0 1 st = BitVec.extractLsb' 0 1 (BitVec.extractLsb' 0 18 st) := by
    plumb_bv_bits
  simp only [ethTxActive, activeF, EthF.en, unpackF, h]

/-! ## Bit timing -/

/-- Phases that carry bits: preamble/SFD, data, FCS. -/
def bitPhase (f : EthF) : Prop := f.phase = 1#3 ∨ f.phase = 2#3 ∨ f.phase = 3#3

/-- The block is at the start of a bit. -/
structure BitStart (f : EthF) : Prop where
  en    : f.en = true
  phase : bitPhase f
  half  : f.half = 0#1
  cnt   : f.cnt = f.h1 - 1#5

/-- The lanes' inputs on successive cycles, and the fields after `n` run-mode cycles. -/
def runF : (Nat → EthIn) → EthF → Nat → EthF
  | _, f, 0 => f
  | g, f, n + 1 => runF (fun k => g (k + 1)) (stepF f (g 0)) n

theorem runF_succ' (g : Nat → EthIn) (f : EthF) (n : Nat) :
    runF g f (n + 1) = stepF (runF g f n) (g n) := by
  induction n generalizing g f with
  | zero => rfl
  | succ n ih => rw [runF, ih, runF]

theorem bitPhase_ne (f : EthF) (h : bitPhase f) :
    (f.phase == 0#3) = false ∧ (f.phase == 4#3) = false ∧ (f.phase == 5#3) = false := by
  rcases h with h | h | h <;> simp [h]

/-- The parts of the fields that a counting cycle leaves alone. -/
structure Same (f g : EthF) : Prop where
  cfg   : g.cfg = f.cfg
  phase : g.phase = f.phase
  sh    : g.sh = f.sh
  half  : g.half = f.half
  bitIx : g.bitIx = f.bitIx
  byteN : g.byteN = f.byteN
  crc   : g.crc = f.crc

/-- One cycle inside a half-bit (`cnt ≠ 0`): only the counter (and the holding register) move. -/
theorem stepF_count (f : EthF) (i : EthIn) (hp : bitPhase f) (hc : (f.cnt == 0#5) = false) :
    Same f (stepF f i) ∧ (stepF f i).cnt = f.cnt - 1#5 := by
  obtain ⟨h0, h4, h5⟩ := bitPhase_ne f hp
  simp only [stepF, h0, h4, h5, hc, Bool.not_false, Bool.true_and, Bool.false_and,
    Bool.and_false, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> first | rfl | trivial

/-- Counting down: from counter `c`, after `k ≤ c` cycles the counter is `c - k` and nothing
    else visible has changed. -/
theorem runF_count (g : Nat → EthIn) (f : EthF) (hp : bitPhase f) (k : Nat)
    (hk : k ≤ f.cnt.toNat) :
    Same f (runF g f k) ∧ (runF g f k).cnt.toNat = f.cnt.toNat - k := by
  induction k with
  | zero => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [runF]⟩
  | succ k ih =>
    obtain ⟨⟨c1, p1, s1, h1, i1, b1, r1⟩, n1⟩ := ih (by omega)
    have hp' : bitPhase (runF g f k) := by unfold bitPhase; rw [p1]; exact hp
    have hc : ((runF g f k).cnt == 0#5) = false := by
      have : (runF g f k).cnt ≠ 0#5 := by
        intro h; rw [h] at n1; simp at n1; omega
      simpa using this
    obtain ⟨⟨c2, p2, s2, h2, i2, b2, r2⟩, n2⟩ := stepF_count _ (g k) hp' hc
    rw [runF_succ']
    refine ⟨⟨c2.trans c1, p2.trans p1, s2.trans s1, h2.trans h1, i2.trans i1, b2.trans b1,
      r2.trans r1⟩, ?_⟩
    rw [n2, BitVec.toNat_sub]
    have hlt := (runF g f k).cnt.isLt
    simp only [BitVec.toNat_ofNat] at *
    omega

/-- The mid-bit cycle (`cnt = 0`, first half): switch to the second half, counter `h2 - 1`. -/
theorem stepF_mid (f : EthF) (i : EthIn) (hp : bitPhase f) (hc : f.cnt = 0#5) (hh : f.half = 0#1) :
    Same { f with half := 1#1 } (stepF f i) ∧ (stepF f i).cnt = f.h2 - 1#5 := by
  obtain ⟨h0, h4, h5⟩ := bitPhase_ne f hp
  simp only [stepF, h0, h4, h5, hc, hh, Bool.not_false, Bool.true_and, Bool.false_and,
    Bool.and_false, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> first | rfl | trivial

/-- The last cycle of a bit (`cnt = 0`, second half): the next bit starts, or TP_IDL. -/
theorem stepF_end (f : EthF) (i : EthIn) (hp : bitPhase f) (hc : f.cnt = 0#5) (hh : f.half = 1#1) :
    (stepF f i).cfg = f.cfg ∧ (stepF f i).half = 0#1 ∧ (stepF f i).cnt = f.h1 - 1#5 ∧
    (bitPhase (stepF f i) ∨ (stepF f i).phase = 4#3) := by
  obtain ⟨h0, h4, h5⟩ := bitPhase_ne f hp
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [stepF, h0, h4, h5, hc, hh, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  · simp only [stepF, h0, h4, h5, hc, hh, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    simp [EthF.h1]
  · have key : (stepF f i).phase = 1#3 ∨ (stepF f i).phase = 2#3 ∨ (stepF f i).phase = 3#3 ∨
        (stepF f i).phase = 4#3 ∨ (stepF f i).phase = f.phase := by
      generalize hx : (stepF f i).phase = x
      simp only [stepF, h0, h4, h5, Bool.false_and, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte] at hx
      subst hx
      repeat' split
      all_goals simp
    unfold bitPhase
    rcases key with k | k | k | k | k
    · exact Or.inl (Or.inl k)
    · exact Or.inl (Or.inr (Or.inl k))
    · exact Or.inl (Or.inr (Or.inr k))
    · exact Or.inr k
    · rw [k]; exact Or.inl hp

theorem runF_add (g : Nat → EthIn) (f : EthF) (m n : Nat) :
    runF g f (m + n) = runF (fun k => g (k + m)) (runF g f m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, runF_succ', ih, runF_succ']
    simp only [Nat.add_comm n m]

theorem sub_one_toNat (x : BitVec 5) (h : x ≠ 0#5) : (x - 1#5).toNat = x.toNat - 1 := by
  bv_omega

theorem lineF_bit (f : EthF) (hp : bitPhase f) :
    lineF f = if f.half = 0#1 then ~~~(BitVec.extractLsb' 0 1 f.sh) else BitVec.extractLsb' 0 1 f.sh := by
  obtain ⟨_, h4, _⟩ := bitPhase_ne f hp
  simp only [lineF, h4, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]

theorem activeF_bit (f : EthF) (hp : bitPhase f) (he : f.en = true) : activeF f = true := by
  obtain ⟨h0, _, h5⟩ := bitPhase_ne f hp
  simp only [activeF, he, h0, h5, Bool.not_false, Bool.and_self]

theorem same_bitPhase {f g : EthF} (h : Same f g) (hp : bitPhase f) : bitPhase g := by
  unfold bitPhase; rw [h.phase]; exact hp

theorem same_en {f g : EthF} (h : Same f g) : g.en = f.en := by
  simp only [EthF.en, h.cfg]

/-- **Bit cell.** From the start of a bit, with `h1, h2 ≥ 1` and any lane inputs: TX+ is `~b` and
    driven for the first `h1` cycles, `b` and driven for the next `h2`, and after `h1 + h2` cycles
    the block is at the start of the next bit, or in TP_IDL, with the same configuration. -/
theorem bit_cell (g : Nat → EthIn) (f : EthF) (hs : BitStart f) (h1 : f.h1 ≠ 0#5) (h2 : f.h2 ≠ 0#5) :
    (∀ k, k < f.h1.toNat →
      lineF (runF g f k) = ~~~(BitVec.extractLsb' 0 1 f.sh) ∧ activeF (runF g f k) = true) ∧
    (∀ k, f.h1.toNat ≤ k → k < f.h1.toNat + f.h2.toNat →
      lineF (runF g f k) = BitVec.extractLsb' 0 1 f.sh ∧ activeF (runF g f k) = true) ∧
    (runF g f (f.h1.toNat + f.h2.toNat)).cfg = f.cfg ∧
    (BitStart (runF g f (f.h1.toNat + f.h2.toNat)) ∨
      (runF g f (f.h1.toNat + f.h2.toNat)).phase = 4#3) := by
  have hc : f.cnt.toNat = f.h1.toNat - 1 := by rw [hs.cnt]; exact sub_one_toNat _ h1
  have hpos1 : 0 < f.h1.toNat := by
    have : f.h1.toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by simp [h]))
    omega
  have hpos2 : 0 < f.h2.toNat := by
    have : f.h2.toNat ≠ 0 := fun h => h2 (BitVec.eq_of_toNat_eq (by simp [h]))
    omega
  -- first half
  have first : ∀ k, k ≤ f.h1.toNat - 1 → Same f (runF g f k) ∧
      (runF g f k).cnt.toNat = f.h1.toNat - 1 - k := by
    intro k hk
    obtain ⟨hS, hn⟩ := runF_count g f hs.phase k (by omega)
    exact ⟨hS, by rw [hn, hc]⟩
  -- the mid-bit cycle
  let a := f.h1.toNat
  obtain ⟨hSm, hnm⟩ := first (a - 1) (Nat.le_refl _)
  have hcm : (runF g f (a - 1)).cnt = 0#5 := by
    apply BitVec.eq_of_toNat_eq; rw [hnm]; simp; omega
  have hpm := same_bitPhase hSm hs.phase
  obtain ⟨hSa, hna⟩ := stepF_mid _ (g (a - 1)) hpm hcm (by rw [hSm.half]; exact hs.half)
  have hA : runF g f a = stepF (runF g f (a - 1)) (g (a - 1)) := by
    rw [← runF_succ']; congr 1; omega
  rw [← hA] at hSa hna
  have ePh : (runF g f a).phase = (runF g f (a - 1)).phase := hSa.phase
  have eSh : (runF g f a).sh = (runF g f (a - 1)).sh := hSa.sh
  have eHf : (runF g f a).half = 1#1 := hSa.half
  have eCf : (runF g f a).cfg = (runF g f (a - 1)).cfg := hSa.cfg
  have hpa : bitPhase (runF g f a) := by unfold bitPhase; rw [ePh]; exact hpm
  have hcfgm : (runF g f (a - 1)).cfg = f.cfg := hSm.cfg
  have hna' : (runF g f a).cnt.toNat = f.h2.toNat - 1 := by
    rw [hna, EthF.h2, hcfgm]; exact sub_one_toNat _ h2
  -- second half
  have second : ∀ j, j ≤ f.h2.toNat - 1 → Same (runF g f a) (runF g f (a + j)) ∧
      (runF g f (a + j)).cnt.toNat = f.h2.toNat - 1 - j := by
    intro j hj
    rw [runF_add]
    obtain ⟨hS, hn⟩ := runF_count _ (runF g f a) hpa j (by omega)
    exact ⟨hS, by rw [hn, hna']⟩
  have hshA : (runF g f a).sh = f.sh := by rw [eSh]; exact hSm.sh
  have hhA : (runF g f a).half = 1#1 := eHf
  have henA : (runF g f a).en = true := by
    simp only [EthF.en, eCf, hcfgm]; exact hs.en
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨hS, _⟩ := first k (by omega)
    have hp := same_bitPhase hS hs.phase
    refine ⟨?_, activeF_bit _ hp (by rw [same_en hS]; exact hs.en)⟩
    rw [lineF_bit _ hp, hS.half, hs.half, hS.sh]; simp
  · intro k hk1 hk2
    obtain ⟨hS, _⟩ := second (k - a) (by omega)
    rw [show a + (k - a) = k by omega] at hS
    have hp := same_bitPhase hS hpa
    refine ⟨?_, activeF_bit _ hp (by rw [same_en hS]; exact henA)⟩
    rw [lineF_bit _ hp, hS.half, hhA, hS.sh, hshA]; simp
  · -- the last cycle
    let d := f.h2.toNat - 1
    obtain ⟨hSd, hnd⟩ := second d (Nat.le_refl _)
    have hcd : (runF g f (a + d)).cnt = 0#5 := by
      apply BitVec.eq_of_toNat_eq; rw [hnd]; simp [d]
    have hpd := same_bitPhase hSd hpa
    obtain ⟨ec, eh, en, ep⟩ := stepF_end _ (g (a + d)) hpd hcd (by rw [hSd.half]; exact hhA)
    have hE : runF g f (a + f.h2.toNat) = stepF (runF g f (a + d)) (g (a + d)) := by
      rw [← runF_succ']; congr 1; omega
    rw [hE]
    have hcfg : (stepF (runF g f (a + d)) (g (a + d))).cfg = f.cfg := by
      rw [ec, hSd.cfg, eCf, hcfgm]
    refine ⟨hcfg, ?_⟩
    rcases ep with ep | ep
    · refine Or.inl ⟨?_, ep, eh, ?_⟩
      · simp only [EthF.en, hcfg]; exact hs.en
      · rw [en]; simp only [EthF.h1, hSd.cfg, eCf, hcfgm, hcfg]
    · exact Or.inr ep

theorem ethF_eq (P f : EthF) (c : P.cfg = f.cfg) (p : P.phase = f.phase) (s : P.sh = f.sh)
    (bi : P.bitIx = f.bitIx) (bn : P.byteN = f.byteN) (r : P.crc = f.crc) (h : P.half = 1#1)
    (n : P.cnt = 0#5) :
    P = { f with half := 1#1, cnt := 0#5, holdV := P.holdV, hold := P.hold } := by
  cases P; cases f; simp_all

/-- **The last cycle of a bit.** From the start of a bit, after `h1 + h2 - 1` cycles (any inputs)
    every field is as at the start except the half (1), the counter (0) and the holding
    register. -/
theorem bit_pre (g : Nat → EthIn) (f : EthF) (hs : BitStart f) (h1 : f.h1 ≠ 0#5) (h2 : f.h2 ≠ 0#5) :
    let P := runF g f (f.h1.toNat + f.h2.toNat - 1)
    P = { f with half := 1#1, cnt := 0#5, holdV := P.holdV, hold := P.hold } := by
  intro P
  have hc : f.cnt.toNat = f.h1.toNat - 1 := by rw [hs.cnt]; exact sub_one_toNat _ h1
  have hpos1 : 0 < f.h1.toNat := by
    have : f.h1.toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by simp [h]))
    omega
  have hpos2 : 0 < f.h2.toNat := by
    have : f.h2.toNat ≠ 0 := fun h => h2 (BitVec.eq_of_toNat_eq (by simp [h]))
    omega
  let a := f.h1.toNat
  obtain ⟨hSm, hnm⟩ := runF_count g f hs.phase (a - 1) (by omega)
  have hcm : (runF g f (a - 1)).cnt = 0#5 := by
    apply BitVec.eq_of_toNat_eq; rw [hnm, hc]; simp; omega
  have hpm := same_bitPhase hSm hs.phase
  obtain ⟨hSa, hna⟩ := stepF_mid _ (g (a - 1)) hpm hcm (by rw [hSm.half]; exact hs.half)
  have hA : runF g f a = stepF (runF g f (a - 1)) (g (a - 1)) := by
    rw [← runF_succ']; congr 1; omega
  rw [← hA] at hSa hna
  have eCf : (runF g f a).cfg = (runF g f (a - 1)).cfg := hSa.cfg
  have ePh : (runF g f a).phase = (runF g f (a - 1)).phase := hSa.phase
  have eSh : (runF g f a).sh = (runF g f (a - 1)).sh := hSa.sh
  have eBi : (runF g f a).bitIx = (runF g f (a - 1)).bitIx := hSa.bitIx
  have eBn : (runF g f a).byteN = (runF g f (a - 1)).byteN := hSa.byteN
  have eCr : (runF g f a).crc = (runF g f (a - 1)).crc := hSa.crc
  have eHf : (runF g f a).half = 1#1 := hSa.half
  have hpa : bitPhase (runF g f a) := by unfold bitPhase; rw [ePh]; exact hpm
  have hna' : (runF g f a).cnt.toNat = f.h2.toNat - 1 := by
    rw [hna, EthF.h2, hSm.cfg]; exact sub_one_toNat _ h2
  obtain ⟨hSd, hnd⟩ := runF_count _ (runF g f a) hpa (f.h2.toNat - 1) (by omega)
  rw [← runF_add] at hSd hnd
  have hP : P = runF g f (a + (f.h2.toNat - 1)) := by
    show runF g f (f.h1.toNat + f.h2.toNat - 1) = _; congr 1; omega
  rw [hP]
  apply ethF_eq
  · rw [hSd.cfg, eCf, hSm.cfg]
  · rw [hSd.phase, ePh, hSm.phase]
  · rw [hSd.sh, eSh, hSm.sh]
  · rw [hSd.bitIx, eBi, hSm.bitIx]
  · rw [hSd.byteN, eBn, hSm.byteN]
  · rw [hSd.crc, eCr, hSm.crc]
  · rw [hSd.half, eHf]
  · apply BitVec.eq_of_toNat_eq; rw [hnd, hna']; simp

/-- Inside a bit (before its last cycle) the block is in the first half or still counting, and
    every field but the counter, the half and the holding register is as at the start. -/
theorem bit_inner (g : Nat → EthIn) (f : EthF) (hs : BitStart f) (h1 : f.h1 ≠ 0#5) (h2 : f.h2 ≠ 0#5)
    (k : Nat) (hk : k < f.h1.toNat + f.h2.toNat - 1) :
    ((runF g f k).half = 0#1 ∨ (runF g f k).cnt ≠ 0#5) ∧ (runF g f k).phase = f.phase ∧
    (runF g f k).bitIx = f.bitIx ∧ (runF g f k).byteN = f.byteN := by
  have hc : f.cnt.toNat = f.h1.toNat - 1 := by rw [hs.cnt]; exact sub_one_toNat _ h1
  have hpos1 : 0 < f.h1.toNat := by
    have : f.h1.toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by simp [h]))
    omega
  let a := f.h1.toNat
  by_cases hka : k < a
  · obtain ⟨hS, _⟩ := runF_count g f hs.phase k (by omega)
    exact ⟨Or.inl (by rw [hS.half]; exact hs.half), hS.phase, hS.bitIx, hS.byteN⟩
  · obtain ⟨hSm, hnm⟩ := runF_count g f hs.phase (a - 1) (by omega)
    have hcm : (runF g f (a - 1)).cnt = 0#5 := by
      apply BitVec.eq_of_toNat_eq; rw [hnm, hc]; simp; omega
    have hpm := same_bitPhase hSm hs.phase
    obtain ⟨hSa, hna⟩ := stepF_mid _ (g (a - 1)) hpm hcm (by rw [hSm.half]; exact hs.half)
    have hA : runF g f a = stepF (runF g f (a - 1)) (g (a - 1)) := by
      rw [← runF_succ']; congr 1; omega
    rw [← hA] at hSa hna
    have ePh : (runF g f a).phase = (runF g f (a - 1)).phase := hSa.phase
    have eBi : (runF g f a).bitIx = (runF g f (a - 1)).bitIx := hSa.bitIx
    have eBn : (runF g f a).byteN = (runF g f (a - 1)).byteN := hSa.byteN
    have hpa : bitPhase (runF g f a) := by unfold bitPhase; rw [ePh]; exact hpm
    have hna' : (runF g f a).cnt.toNat = f.h2.toNat - 1 := by
      rw [hna, EthF.h2, hSm.cfg]; exact sub_one_toNat _ h2
    obtain ⟨hSd, hnd⟩ := runF_count _ (runF g f a) hpa (k - a) (by omega)
    rw [← runF_add, show a + (k - a) = k by omega] at hSd hnd
    refine ⟨Or.inr fun h0 => ?_, by rw [hSd.phase, ePh, hSm.phase], by rw [hSd.bitIx, eBi, hSm.bitIx],
      by rw [hSd.byteN, eBn, hSm.byteN]⟩
    rw [h0, hna'] at hnd
    simp at hnd
    omega

/-- **10 Mbit/s.** With the shipped configuration `h1 = 3, h2 = 2`, every bit of the preamble,
    data and FCS lasts exactly 5 cycles (100 ns at 50 MHz): TX+ is `~b` for cycles 0–2 and `b` for
    cycles 3–4, the pins are driven throughout, and cycle 5 starts the next bit or TP_IDL. -/
theorem bit_cell_10M (g : Nat → EthIn) (f : EthF) (hs : BitStart f) (h1 : f.h1 = 3#5)
    (h2 : f.h2 = 2#5) :
    (∀ k, k < 3 → lineF (runF g f k) = ~~~(BitVec.extractLsb' 0 1 f.sh) ∧ activeF (runF g f k) = true) ∧
    (∀ k, 3 ≤ k → k < 5 → lineF (runF g f k) = BitVec.extractLsb' 0 1 f.sh ∧ activeF (runF g f k) = true) ∧
    (runF g f 5).cfg = f.cfg ∧ (BitStart (runF g f 5) ∨ (runF g f 5).phase = 4#3) := by
  have h := bit_cell g f hs (by rw [h1]; decide) (by rw [h2]; decide)
  rw [h1, h2] at h
  exact h

/-- A frame starts on a bit boundary: when the idle, enabled block holds a byte, the next cycle
    is the start of the first preamble bit (`sh = 0x55`). -/
theorem start_bitStart (f : EthF) (i : EthIn) (he : f.en = true) (hp : f.phase = 0#3)
    (hv : f.holdV = 1#1) : BitStart (stepF f i) ∧ (stepF f i).sh = 0x55#8 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
  simp only [stepF, hp, hv, beq_self_eq_true, Bool.true_and, Bool.and_true, ↓reduceIte,
    Bool.true_or, EthF.en, EthF.h1, bitPhase] <;> first | exact he | simp | rfl

end Plumb.Proofs.EthTx
