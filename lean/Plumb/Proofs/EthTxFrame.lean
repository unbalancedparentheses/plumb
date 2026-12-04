import Plumb.Proofs.EthTxTiming
import Plumb.Spec.Codec

/-!
# 10BASE-T serializer: a whole frame (`Plumb.Proofs.EthTxFrame`)

From an idle, empty, enabled block (FCS on, half-bits `h1, h2 ≥ 1`), given the bytes `bs` the
source lanes hand over, the serializer's TX+ carries the whole frame
`frameBytes bs` = 7×`0x55`, `0xD5`, `bs`, then the four bytes of `crc32 bs` (least significant
first), every byte LSB first and every bit as `~b` for `h1` cycles then `b` for `h2` cycles; then
TP_IDL (TX+ high) for `3·h1 + 2·h2` cycles; then the block releases its pins
(`frame_emission`). `crc32` is the IEEE 802.3 CRC-32 (reflected `0xEDB88320`, preset all ones,
final complement; `crc32_check`: `crc32 "123456789" = 0xCBF43926`).

**Hand-over hypothesis** (`FrameHyp`). The lanes hand over `bs[0]` on cycle 0, and byte `j + 1`
is the first byte handed over in the `8·B`-cycle window that starts on the last cycle of byte
`j - 1` (`B = h1 + h2`); after the last byte, nothing in that window. This is exactly what the
one-byte holding register needs: a byte handed over too early (while the register is full) is
dropped, and a missing byte ends the frame. `SchedHyp` states the same thing as a schedule:
byte `j` is handed over on cycle `s j` and on no other cycle, with `s 0 = 0` and
`s (j + 1)` inside byte `j` (`SchedHyp.frame`). The hypothesis is about the source lanes'
`HOST_TX` cycles; it is not derived from the timing checker.

Proof: the step is split into the step without inputs plus a latch on the holding register
(`stepF_split`); the holding register only matters on a byte's last cycle, so each byte is
`bit_cell`-style stretches without inputs (`byte_pure`, `byte_run`) and one decision step
(`end_pre`, `end_sfd`, `end_data_next`, `end_data_last`, `end_fcs`, `end_fcs_last`). Induction over
the preamble (`frame_pre`), the data (`frame_data`, CRC accumulated) and the FCS (`frame_fcs`).

Kernel-checked (no `bv_decide`).
-/

namespace Plumb.Proofs.EthTx

open Plumb.Spec

/-! ## The holding register -/

/-- No lane presents a byte. -/
def noIn : EthIn := ⟨0#4, 0#4, 0#8, 0#8, 0#8, 0#8⟩

/-- The byte a lane in the source mask hands over this cycle (lowest lane first), if any. -/
def pushOf (cfg : BitVec 18) (i : EthIn) : Option (BitVec 8) :=
  if (BitVec.extractLsb' 2 4 cfg &&& i.laneEn &&& i.vld) == 0#4 then none
  else some
    (if BitVec.extractLsb' 0 1 (BitVec.extractLsb' 2 4 cfg &&& i.laneEn &&& i.vld) == 1#1 then i.d0
     else if BitVec.extractLsb' 1 1 (BitVec.extractLsb' 2 4 cfg &&& i.laneEn &&& i.vld) == 1#1 then i.d1
     else if BitVec.extractLsb' 2 1 (BitVec.extractLsb' 2 4 cfg &&& i.laneEn &&& i.vld) == 1#1 then i.d2
     else i.d3)

/-- The holding register `(valid, byte)` takes a handed-over byte only when empty. -/
def latch (s : BitVec 1 × BitVec 8) : Option (BitVec 8) → BitVec 1 × BitVec 8
  | none => s
  | some d => if s.1 == 0#1 then (1#1, d) else s

/-- A decision cycle: the last cycle of a byte after which the block wants a data byte (end of
    the SFD, or end of a data byte). Only here does the holding register affect the line. -/
def decF (f : EthF) : Bool :=
  !(f.phase == 0#3) && f.cnt == 0#5 && f.half == 1#1 && !(f.phase == 4#3) && f.bitIx == 7#3 &&
    (f.phase == 2#3 || f.phase == 1#3 && f.byteN == 7#4)

theorem EthF.ext' {f g : EthF} (c : f.cfg = g.cfg) (p : f.phase = g.phase) (h : f.hold = g.hold)
    (hv : f.holdV = g.holdV) (s : f.sh = g.sh) (bi : f.bitIx = g.bitIx) (bn : f.byteN = g.byteN)
    (hf : f.half = g.half) (cn : f.cnt = g.cnt) (cr : f.crc = g.crc) : f = g := by
  cases f; cases g; simp_all

theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by bv_omega

theorem stepF_noIn_hold (f : EthF) :
    (stepF f noIn).hold = f.hold ∧
    (stepF f noIn).holdV = if (decF f && f.holdV == 1#1) then 0#1 else f.holdV := by
  simp [stepF, noIn, decF]

/-- One cycle = the cycle without inputs, with the holding register latching the handed-over
    byte. -/
theorem stepF_split (f : EthF) (i : EthIn) :
    stepF f i = { stepF f noIn with
      holdV := (latch ((stepF f noIn).holdV, f.hold) (pushOf f.cfg i)).1,
      hold := (latch ((stepF f noIn).holdV, f.hold) (pushOf f.cfg i)).2 } := by
  have e : (!(f.phase == 0#3) && f.cnt == 0#5 && f.half == 1#1 && !(f.phase == 4#3) &&
      f.bitIx == 7#3 && (f.phase == 2#3 || f.phase == 1#3 && f.byteN == 7#4)) = decF f := rfl
  refine EthF.ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rfl
  all_goals
    simp only [stepF, noIn, pushOf, latch]
    rw [e]
    generalize decF f = d
    generalize (BitVec.extractLsb' 2 4 f.cfg &&& i.laneEn &&& i.vld) = p
    cases d <;> cases hp : (p == 0#4) <;> rcases bv1_cases f.holdV with hv | hv <;>
      simp [hv, hp]

/-- Off a decision cycle, the step without inputs does not look at the holding register. -/
theorem stepF_indep (f : EthF) (v : BitVec 1) (h : BitVec 8) (hd : decF f = false)
    (hi : (f.phase == 0#3) = false) :
    stepF { f with holdV := v, hold := h } noIn = { stepF f noIn with holdV := v, hold := h } := by
  have e : (!(f.phase == 0#3) && f.cnt == 0#5 && f.half == 1#1 && !(f.phase == 4#3) &&
      f.bitIx == 7#3 && (f.phase == 2#3 || f.phase == 1#3 && f.byteN == 7#4)) = decF f := rfl
  refine EthF.ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (simp only [stepF, noIn]; (try rw [e]); (try rw [hd]); (try simp [hi]))

/-- The holding register after `n` cycles of hand-overs `ps`. -/
def latchRun (s : BitVec 1 × BitVec 8) (ps : Nat → Option (BitVec 8)) : Nat → BitVec 1 × BitVec 8
  | 0 => s
  | n + 1 => latch (latchRun s ps n) (ps n)

theorem runF_cfg (g : Nat → EthIn) (f : EthF) (n : Nat) : (runF g f n).cfg = f.cfg := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runF_succ']; exact ih

/-- The run without inputs. -/
abbrev runN (f : EthF) (n : Nat) : EthF := runF (fun _ => noIn) f n

/-- **A stretch without decision cycles.** If none of the first `K` cycles is a decision cycle,
    the run is the run without inputs, with the holding register latching what the lanes hand
    over. -/
theorem runF_hold (g : Nat → EthIn) (f : EthF) (K : Nat)
    (hd : ∀ k, k < K → decF (runN f k) = false ∧ ((runN f k).phase == 0#3) = false) :
    runF g f K = { runN f K with
      holdV := (latchRun (f.holdV, f.hold) (fun k => pushOf f.cfg (g k)) K).1,
      hold := (latchRun (f.holdV, f.hold) (fun k => pushOf f.cfg (g k)) K).2 } := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [runF_succ', ih (fun k hk => hd k (by omega))]
    rw [show runN f (K + 1) = stepF (runN f K) noIn from runF_succ' _ _ _]
    obtain ⟨hK, hI⟩ := hd K (by omega)
    rw [stepF_split, stepF_indep _ _ _ hK hI]
    simp only [latchRun, runF_cfg]

/-! ## One bit, one byte -/

theorem runN_hold (f : EthF) (k : Nat) (hd : ∀ j, j < k → decF (runN f j) = false) :
    (runN f k).holdV = f.holdV ∧ (runN f k).hold = f.hold := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hd j (by omega))
    rw [show runN f (k + 1) = stepF (runN f k) noIn from runF_succ' _ _ _]
    obtain ⟨e1, e2⟩ := stepF_noIn_hold (runN f k)
    rw [hd k (by omega)] at e2
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at e2
    exact ⟨e2.trans h1, e1.trans h2⟩

/-- The bit period `h1 + h2` in cycles. -/
abbrev EthF.B (f : EthF) : Nat := f.h1.toNat + f.h2.toNat

theorem B_pos (f : EthF) (h1 : f.h1 ≠ 0#5) : 1 ≤ f.B := by
  have : f.h1.toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by simp [h]))
  unfold EthF.B; omega

theorem decF_of_inner (f : EthF) (h : f.half = 0#1 ∨ f.cnt ≠ 0#5) : decF f = false := by
  unfold decF
  rcases h with h | h
  · simp [h]
  · simp [h]

theorem decF_of_bitIx (f : EthF) (h : f.bitIx ≠ 7#3) : decF f = false := by
  unfold decF; simp [h]

/-- The last cycle of a bit that is not the last bit of its byte (no inputs). -/
theorem stepF_bitEnd (f : EthF) (hp : bitPhase f) (hb : f.bitIx ≠ 7#3) (hs : BitStart f) :
    stepF { f with half := 1#1, cnt := 0#5 } noIn =
      { f with
        crc := (if f.phase = 2#3 then ethCrcStep f.crc (BitVec.extractLsb' 0 1 f.sh) else f.crc)
        sh := (0#1 ++ BitVec.extractLsb' 1 7 f.sh)
        bitIx := (f.bitIx + 1#3) } := by
  obtain ⟨h0, h4, h5⟩ := bitPhase_ne f hp
  have hb' : (f.bitIx == 7#3) = false := by simpa using hb
  refine EthF.ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  simp only [stepF, noIn, h0, h4, h5, hb', Bool.not_false, Bool.true_and, Bool.and_true,
    Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte, BitVec.and_zero]
  all_goals first
    | rfl
    | (rw [hs.half]; decide)
    | (rw [hs.cnt]; rfl)
    | (rcases hp with h | h | h <;> simp [h])
    | skip

/-- The last cycle of a bit, without inputs: everything as at its start but half and counter. -/
theorem pre_end_pure (F : EthF) (hs : BitStart F) (h1 : F.h1 ≠ 0#5) (h2 : F.h2 ≠ 0#5) :
    runN F (F.B - 1) = { F with half := 1#1, cnt := 0#5 } := by
  have hP : runN F (F.B - 1) = { F with
      half := 1#1
      cnt := 0#5
      holdV := (runN F (F.B - 1)).holdV
      hold := (runN F (F.B - 1)).hold } :=
    bit_pre (fun _ => noIn) F hs h1 h2
  have hh := runN_hold F (F.B - 1) (fun j hj =>
    decF_of_inner _ (bit_inner (fun _ => noIn) F hs h1 h2 j hj).1)
  rw [hh.1, hh.2] at hP
  exact hP

/-- One whole bit that is not the last of its byte, without inputs. -/
theorem bit_full (F : EthF) (hs : BitStart F) (hb : F.bitIx ≠ 7#3) (h1 : F.h1 ≠ 0#5)
    (h2 : F.h2 ≠ 0#5) :
    runN F F.B = { F with
      crc := (if F.phase = 2#3 then ethCrcStep F.crc (BitVec.extractLsb' 0 1 F.sh) else F.crc)
      sh := (0#1 ++ BitVec.extractLsb' 1 7 F.sh)
      bitIx := (F.bitIx + 1#3) } := by
  have hB := B_pos F h1
  rw [show F.B = (F.B - 1) + 1 by omega,
    show runN F (F.B - 1 + 1) = stepF (runN F (F.B - 1)) noIn from runF_succ' _ _ _,
    pre_end_pure F hs h1 h2]
  exact stepF_bitEnd F hs.phase hb hs

/-- CRC-32 register after the first `i` bits of `x` (LSB first). -/
def crcBits (c : BitVec 32) (x : BitVec 8) : Nat → BitVec 32
  | 0 => c
  | i + 1 => ethCrcStep (crcBits c x i) (BitVec.extractLsb' i 1 x)

theorem shr_ushift (x : BitVec 8) (i : Nat) :
    0#1 ++ BitVec.extractLsb' 1 7 (x >>> i) = x >>> (i + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight]
  by_cases h : j < 7
  · rw [if_pos h, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
    simp only [h, decide_true, Bool.true_and]
    congr 1; omega
  · rw [if_neg h]
    have : j = 7 := by omega
    subst this
    simp only [BitVec.getLsbD_zero, Nat.sub_self]
    exact (BitVec.getLsbD_of_ge x _ (by omega)).symm

theorem bit0_ushift (x : BitVec 8) (i : Nat) :
    BitVec.extractLsb' 0 1 (x >>> i) = BitVec.extractLsb' i 1 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : j = 0 := by omega
  subst this
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]

/-- The first `i ≤ 7` bits of a byte, without inputs: shift register `x >>> i`, bit index `i`,
    CRC over the first `i` bits (data bytes only). -/
theorem byte_pure (f : EthF) (hs : BitStart f) (hb0 : f.bitIx = 0#3) (h1 : f.h1 ≠ 0#5)
    (h2 : f.h2 ≠ 0#5) (i : Nat) (hi : i ≤ 7) :
    runN f (i * f.B) = { f with
      crc := (if f.phase = 2#3 then crcBits f.crc f.sh i else f.crc)
      sh := (f.sh >>> i)
      bitIx := (BitVec.ofNat 3 i) } := by
  induction i with
  | zero =>
    simp only [Nat.zero_mul]
    show f = _
    apply EthF.ext' <;> first | rfl | exact hb0 | (simp [crcBits])
  | succ i ih =>
    have ih := ih (by omega)
    show runF (fun _ => noIn) f ((i + 1) * f.B) = _
    rw [Nat.succ_mul, runF_add]
    rw [show runF (fun _ => noIn) f (i * f.B) = _ from ih]
    let F : EthF := { f with
      crc := (if f.phase = 2#3 then crcBits f.crc f.sh i else f.crc)
      sh := (f.sh >>> i)
      bitIx := (BitVec.ofNat 3 i) }
    have hF : BitStart F := ⟨hs.en, hs.phase, hs.half, hs.cnt⟩
    have hb : F.bitIx ≠ 7#3 := by
      show BitVec.ofNat 3 i ≠ 7#3
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have := bit_full F hF hb h1 h2
    rw [show F.B = f.B from rfl] at this
    refine Eq.trans this ?_
    apply EthF.ext' <;> try rfl
    · exact shr_ushift f.sh i
    · show BitVec.ofNat 3 i + 1#3 = BitVec.ofNat 3 (i + 1)
      apply BitVec.eq_of_toNat_eq; simp
    · show (if f.phase = 2#3 then ethCrcStep (if f.phase = 2#3 then crcBits f.crc f.sh i else f.crc)
          (BitVec.extractLsb' 0 1 (f.sh >>> i))
          else (if f.phase = 2#3 then crcBits f.crc f.sh i else f.crc)) =
        (if f.phase = 2#3 then crcBits f.crc f.sh (i + 1) else f.crc)
      by_cases hp : f.phase = 2#3 <;> simp [hp, crcBits, bit0_ushift]

/-! ## Byte starts and byte ends -/

/-- The block at the start of a byte: phase `P`, byte counter `m`, shift register `x`, CRC `c`,
    holding register `(V, H)`. -/
def byteStart (cfg : BitVec 18) (P : BitVec 3) (m : BitVec 4) (x : BitVec 8) (c : BitVec 32)
    (V : BitVec 1) (H : BitVec 8) : EthF :=
  ⟨cfg, P, H, V, x, 0#3, m, 0#1, BitVec.extractLsb' 8 5 cfg - 1#5, c⟩

/-- The last cycle of a byte. -/
def byteLast (cfg : BitVec 18) (P : BitVec 3) (m : BitVec 4) (y : BitVec 8) (c : BitVec 32)
    (V : BitVec 1) (H : BitVec 8) : EthF :=
  ⟨cfg, P, H, V, y, 7#3, m, 1#1, 0#5, c⟩

/-- CRC after the first `i` bits of a byte in phase `P` (only data bytes feed the CRC). -/
def crcIf (P : BitVec 3) (c : BitVec 32) (x : BitVec 8) (i : Nat) : BitVec 32 :=
  if P = 2#3 then crcBits c x i else c

theorem byteStart_bitStart (cfg : BitVec 18) (P : BitVec 3) (m : BitVec 4) (x : BitVec 8)
    (c : BitVec 32) (V : BitVec 1) (H : BitVec 8) (he : BitVec.extractLsb' 0 1 cfg == 1#1)
    (hp : P = 1#3 ∨ P = 2#3 ∨ P = 3#3) : BitStart (byteStart cfg P m x c V H) :=
  ⟨he, hp, rfl, rfl⟩

theorem stepF_split' (f : EthF) (i : EthIn) :
    stepF f i = { stepF f noIn with
      holdV := (latch ((stepF f noIn).holdV, f.hold) (pushOf f.cfg i)).1
      hold := (latch ((stepF f noIn).holdV, f.hold) (pushOf f.cfg i)).2 } := stepF_split f i

/-- End of a preamble byte other than the SFD. -/
theorem end_pre (cfg : BitVec 18) (m : BitVec 4) (y : BitVec 8) (c : BitVec 32) (V : BitVec 1)
    (H : BitVec 8) (i : EthIn) (hm : m ≠ 7#4) :
    stepF (byteLast cfg 1#3 m y c V H) i =
      byteStart cfg 1#3 (m + 1#4) (if m = 6#4 then 0xD5#8 else 0x55#8) c
        (latch (V, H) (pushOf cfg i)).1 (latch (V, H) (pushOf cfg i)).2 := by
  have hm' : (m == 7#4) = false := by simpa using hm
  rw [stepF_split']
  refine EthF.ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  simp [stepF, noIn, byteLast, byteStart, hm', hm]

/-- End of the SFD with a byte waiting: the first data byte starts. -/
theorem end_sfd (cfg : BitVec 18) (y : BitVec 8) (c : BitVec 32) (H : BitVec 8) (i : EthIn) :
    stepF (byteLast cfg 1#3 7#4 y c 1#1 H) i =
      byteStart cfg 2#3 0#4 H c (latch (0#1, H) (pushOf cfg i)).1 (latch (0#1, H) (pushOf cfg i)).2 := by
  rw [stepF_split']
  refine EthF.ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  simp [stepF, noIn, byteLast, byteStart]

/-- End of a data byte with the next byte waiting. -/
theorem end_data_next (cfg : BitVec 18) (y : BitVec 8) (c : BitVec 32) (H : BitVec 8) (i : EthIn) :
    stepF (byteLast cfg 2#3 0#4 y c 1#1 H) i =
      byteStart cfg 2#3 0#4 H (ethCrcStep c (BitVec.extractLsb' 0 1 y))
        (latch (0#1, H) (pushOf cfg i)).1 (latch (0#1, H) (pushOf cfg i)).2 := by
  rw [stepF_split']
  refine EthF.ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  simp [stepF, noIn, byteLast, byteStart]

/-- End of the last data byte (nothing waiting, FCS enabled): the FCS starts. -/
theorem end_data_last (cfg : BitVec 18) (y : BitVec 8) (c : BitVec 32) (H : BitVec 8) (i : EthIn)
    (hf : BitVec.extractLsb' 1 1 cfg = 1#1) :
    stepF (byteLast cfg 2#3 0#4 y c 0#1 H) i =
      byteStart cfg 3#3 0#4 (~~~(BitVec.extractLsb' 0 8 (ethCrcStep c (BitVec.extractLsb' 0 1 y))))
        (0#8 ++ BitVec.extractLsb' 8 24 (ethCrcStep c (BitVec.extractLsb' 0 1 y)))
        (latch (0#1, H) (pushOf cfg i)).1 (latch (0#1, H) (pushOf cfg i)).2 := by
  rw [stepF_split']
  refine EthF.ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  simp [stepF, noIn, byteLast, byteStart, hf]

/-- End of an FCS byte other than the last. -/
theorem end_fcs (cfg : BitVec 18) (m : BitVec 4) (y : BitVec 8) (c : BitVec 32) (V : BitVec 1)
    (H : BitVec 8) (i : EthIn) (hm : m ≠ 3#4) :
    stepF (byteLast cfg 3#3 m y c V H) i =
      byteStart cfg 3#3 (m + 1#4) (~~~(BitVec.extractLsb' 0 8 c)) (0#8 ++ BitVec.extractLsb' 8 24 c)
        (latch (V, H) (pushOf cfg i)).1 (latch (V, H) (pushOf cfg i)).2 := by
  have hm' : (m == 3#4) = false := by simpa using hm
  rw [stepF_split']
  refine EthF.ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  simp [stepF, noIn, byteLast, byteStart, hm', hm]

/-- End of the last FCS byte: TP_IDL starts. -/
theorem end_fcs_last (cfg : BitVec 18) (y : BitVec 8) (c : BitVec 32) (V : BitVec 1)
    (H : BitVec 8) (i : EthIn) :
    (stepF (byteLast cfg 3#3 3#4 y c V H) i).phase = 4#3 ∧
    (stepF (byteLast cfg 3#3 3#4 y c V H) i).cfg = cfg ∧
    (stepF (byteLast cfg 3#3 3#4 y c V H) i).byteN = 0#4 ∧
    (stepF (byteLast cfg 3#3 3#4 y c V H) i).half = 0#1 ∧
    (stepF (byteLast cfg 3#3 3#4 y c V H) i).cnt = BitVec.extractLsb' 8 5 cfg - 1#5 := by
  simp [stepF, byteLast]

/-! ## A whole byte with inputs -/

/-- Half-bit lengths and bit period of a configuration. -/
abbrev h1n (cfg : BitVec 18) : Nat := (BitVec.extractLsb' 8 5 cfg).toNat
abbrev Bc (cfg : BitVec 18) : Nat := (BitVec.extractLsb' 8 5 cfg).toNat + (BitVec.extractLsb' 13 5 cfg).toNat

/-- TX+ during cycle `k` of a bit carrying `b`. -/
def lvl (cfg : BitVec 18) (b : BitVec 1) (k : Nat) : BitVec 1 := if k < h1n cfg then ~~~b else b

/-- Inputs shifted by `m` cycles. -/
abbrev shiftIn (g : Nat → EthIn) (m : Nat) : Nat → EthIn := fun k => g (k + m)

theorem byte_nodec (cfg : BitVec 18) (P : BitVec 3) (m : BitVec 4) (x : BitVec 8) (c : BitVec 32)
    (V : BitVec 1) (H : BitVec 8) (he : (BitVec.extractLsb' 0 1 cfg == 1#1) = true)
    (hp : P = 1#3 ∨ P = 2#3 ∨ P = 3#3) (h1 : BitVec.extractLsb' 8 5 cfg ≠ 0#5)
    (h2 : BitVec.extractLsb' 13 5 cfg ≠ 0#5) (k : Nat) (hk : k < 8 * Bc cfg - 1) :
    decF (runN (byteStart cfg P m x c V H) k) = false ∧
      ((runN (byteStart cfg P m x c V H) k).phase == 0#3) = false := by
  let S := byteStart cfg P m x c V H
  have hS : BitStart S := byteStart_bitStart cfg P m x c V H he hp
  have hB : 1 ≤ Bc cfg := B_pos S h1
  have hP0 : (P == 0#3) = false := by rcases hp with h | h | h <;> simp [h]
  let i := k / Bc cfg
  let r := k % Bc cfg
  have hk' : k = i * Bc cfg + r := by
    have := Nat.div_add_mod k (Bc cfg); simp only [i, r]; rw [Nat.mul_comm]; omega
  have hi : i ≤ 7 := by
    have : k / Bc cfg < 8 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    omega
  have hr : r < Bc cfg := Nat.mod_lt _ (by omega)
  have hFi := byte_pure S hS rfl h1 h2 i hi
  let Fi : EthF := { S with
      crc := (if S.phase = 2#3 then crcBits S.crc S.sh i else S.crc)
      sh := (S.sh >>> i)
      bitIx := (BitVec.ofNat 3 i) }
  have hFs : BitStart Fi := ⟨hS.en, hS.phase, hS.half, hS.cnt⟩
  have hrun : runN S k = runN Fi r := by
    rw [hk']
    show runF (fun _ => noIn) S (i * S.B + r) = _
    rw [runF_add, show runF (fun _ => noIn) S (i * S.B) = Fi from hFi]
  rw [hrun]
  by_cases hrB : r < Bc cfg - 1
  · obtain ⟨hin, hph, _, _⟩ := bit_inner (fun _ => noIn) Fi hFs h1 h2 r hrB
    exact ⟨decF_of_inner _ hin, by rw [hph]; exact hP0⟩
  · have hr' : r = Fi.B - 1 := by show r = Bc cfg - 1; omega
    have hi7 : i < 7 := by
      rcases Nat.lt_or_ge i 7 with h | h
      · exact h
      · exfalso
        have : i = 7 := by omega
        rw [this] at hk'; omega
    rw [hr', pre_end_pure Fi hFs h1 h2]
    refine ⟨decF_of_bitIx _ ?_, hP0⟩
    show BitVec.ofNat 3 i ≠ 7#3
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 3 by omega)] at this
    simp at this; omega

/-- **A whole byte.** From a byte start in the preamble, data or FCS, with any inputs: bit `i` of
    the byte (LSB first) is on TX+ during cycles `i·B … i·B + B - 1` (`~b` for `h1` cycles, then
    `b`), the pins are driven, and the last cycle of the byte sees the shift register, the CRC
    over the byte's first seven bits (data bytes) and the holding register having latched what
    the lanes handed over. -/
theorem byte_run (g : Nat → EthIn) (cfg : BitVec 18) (P : BitVec 3) (m : BitVec 4) (x : BitVec 8)
    (c : BitVec 32) (V : BitVec 1) (H : BitVec 8) (he : (BitVec.extractLsb' 0 1 cfg == 1#1) = true)
    (hp : P = 1#3 ∨ P = 2#3 ∨ P = 3#3) (h1 : BitVec.extractLsb' 8 5 cfg ≠ 0#5)
    (h2 : BitVec.extractLsb' 13 5 cfg ≠ 0#5) :
    (∀ i, i < 8 → ∀ k, k < Bc cfg →
      lineF (runF g (byteStart cfg P m x c V H) (i * Bc cfg + k)) =
        lvl cfg (BitVec.extractLsb' i 1 x) k ∧
      activeF (runF g (byteStart cfg P m x c V H) (i * Bc cfg + k)) = true) ∧
    runF g (byteStart cfg P m x c V H) (8 * Bc cfg - 1) =
      byteLast cfg P m (x >>> 7) (crcIf P c x 7)
        (latchRun (V, H) (fun k => pushOf cfg (g k)) (8 * Bc cfg - 1)).1
        (latchRun (V, H) (fun k => pushOf cfg (g k)) (8 * Bc cfg - 1)).2 := by
  let S := byteStart cfg P m x c V H
  have hS : BitStart S := byteStart_bitStart cfg P m x c V H he hp
  have hB : 1 ≤ Bc cfg := B_pos S h1
  have nd := byte_nodec cfg P m x c V H he hp h1 h2
  refine ⟨fun i hi k hk => ?_, ?_⟩
  · have hFi := byte_pure S hS rfl h1 h2 i (by omega)
    have hact := runF_hold g S (i * Bc cfg) (fun j hj => nd j (by
      have : i * Bc cfg ≤ 7 * Bc cfg := Nat.mul_le_mul_right _ (by omega)
      omega))
    rw [runF_add]
    let A := runF g S (i * Bc cfg)
    have hA : BitStart A := by
      show BitStart (runF g S (i * Bc cfg))
      rw [hact, show runN S (i * Bc cfg) = _ from hFi]
      exact ⟨hS.en, hS.phase, hS.half, hS.cnt⟩
    have hAsh : A.sh = x >>> i := by
      show (runF g S (i * Bc cfg)).sh = _
      rw [hact, show runN S (i * Bc cfg) = _ from hFi]; rfl
    have hAcfg : A.cfg = cfg := runF_cfg g S _
    have h1A : A.h1 ≠ 0#5 := by simp only [EthF.h1, hAcfg]; exact h1
    have h2A : A.h2 ≠ 0#5 := by simp only [EthF.h2, hAcfg]; exact h2
    obtain ⟨c1, c2, _⟩ := bit_cell (shiftIn g (i * Bc cfg)) A hA h1A h2A
    have hAB : A.h1.toNat = h1n cfg := by simp only [EthF.h1, hAcfg]
    have hAB2 : A.h1.toNat + A.h2.toNat = Bc cfg := by simp only [EthF.h1, EthF.h2, hAcfg]
    unfold lvl
    by_cases hk1 : k < h1n cfg
    · obtain ⟨l, a⟩ := c1 k (by omega)
      simp only [hk1, ↓reduceIte]
      rw [hAsh, bit0_ushift] at l
      exact ⟨l, a⟩
    · obtain ⟨l, a⟩ := c2 k (by omega) (by omega)
      simp only [hk1, ↓reduceIte]
      rw [hAsh, bit0_ushift] at l
      exact ⟨l, a⟩
  · rw [runF_hold g S _ nd]
    have h7 := byte_pure S hS rfl h1 h2 7 (by omega)
    have hpre : runN S (8 * Bc cfg - 1) = runN (runN S (7 * Bc cfg)) (Bc cfg - 1) := by
      show runF (fun _ => noIn) S _ = _
      rw [show 8 * Bc cfg - 1 = 7 * Bc cfg + (Bc cfg - 1) by omega, runF_add]
    rw [hpre, show runN S (7 * Bc cfg) = _ from h7]
    let F7 : EthF := { S with
      crc := (if S.phase = 2#3 then crcBits S.crc S.sh 7 else S.crc)
      sh := (S.sh >>> 7)
      bitIx := (BitVec.ofNat 3 7) }
    have hF7 : BitStart F7 := ⟨hS.en, hS.phase, hS.half, hS.cnt⟩
    rw [show runN F7 (Bc cfg - 1) = _ from pre_end_pure F7 hF7 h1 h2]
    rfl

/-! ## The holding register over a window -/

/-- The first byte handed over in the first `n` cycles, if any. -/
def firstPush (ps : Nat → Option (BitVec 8)) : Nat → Option (BitVec 8)
  | 0 => none
  | n + 1 => match firstPush ps n with
    | some d => some d
    | none => ps n

theorem latch_valid (h : BitVec 8) (o : Option (BitVec 8)) : latch (1#1, h) o = (1#1, h) := by
  cases o <;> simp [latch]

theorem latchRun_valid (h : BitVec 8) (ps : Nat → Option (BitVec 8)) (n : Nat) :
    latchRun (1#1, h) ps n = (1#1, h) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [latchRun, ih]; exact latch_valid h _

theorem latchRun_empty (h : BitVec 8) (ps : Nat → Option (BitVec 8)) (n : Nat) :
    latchRun (0#1, h) ps n = match firstPush ps n with
      | some d => (1#1, d)
      | none => (0#1, h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [latchRun, firstPush, ih]
    cases firstPush ps n with
    | some d => cases ps n <;> simp [latch]
    | none => cases ps n <;> simp [latch]

theorem latchRun_add (s : BitVec 1 × BitVec 8) (ps : Nat → Option (BitVec 8)) (a b : Nat) :
    latchRun s ps (a + b) = latchRun (latchRun s ps a) (fun k => ps (k + a)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, latchRun, ih, latchRun, Nat.add_comm b a]

/-! ## The frame -/

/-- CRC-32 register after a byte, LSB first. -/
def crcByte (c : BitVec 32) (x : BitVec 8) : BitVec 32 := crcBits c x 8

/-- **IEEE 802.3 CRC-32** of a byte string (reflected, polynomial `0xEDB88320`, initial value
    all ones, final complement): the FCS value, sent least significant byte first. -/
def crc32 (bs : List (BitVec 8)) : BitVec 32 := ~~~(bs.foldl crcByte 0xFFFFFFFF#32)

/-- The block's CRC step is the codec's reflected CRC-32 step with the IEEE 802.3 polynomial. -/
theorem ethCrcStep_eq_crcStep32 (c : BitVec 32) (b : BitVec 1) :
    ethCrcStep c b = crcStep32 c 0xEDB88320#32 b := rfl

/-- The standard check value: CRC-32 of ASCII "123456789" is `0xCBF43926`. -/
theorem crc32_check :
    crc32 [0x31#8, 0x32#8, 0x33#8, 0x34#8, 0x35#8, 0x36#8, 0x37#8, 0x38#8, 0x39#8] = 0xCBF43926#32 := by
  set_option maxRecDepth 100000 in rfl

/-- The four FCS bytes, in the order they are sent. -/
def fcsBytes (bs : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.extractLsb' 0 8 (crc32 bs), BitVec.extractLsb' 8 8 (crc32 bs),
   BitVec.extractLsb' 16 8 (crc32 bs), BitVec.extractLsb' 24 8 (crc32 bs)]

/-- Every byte on the wire: preamble, SFD, the data, the FCS. -/
def frameBytes (bs : List (BitVec 8)) : List (BitVec 8) :=
  [0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x55#8, 0xD5#8] ++ bs ++ fcsBytes bs

/-- Cycle on which byte `q` of the frame starts (the preamble starts on cycle 2). -/
abbrev Tq (cfg : BitVec 18) (q : Nat) : Nat := 2 + q * (8 * Bc cfg)

/-- **Hand-over hypothesis.** The block starts idle and empty, enabled with the FCS on and
    half-bits of at least one cycle. On cycle 0 a lane in the source mask hands over the first
    byte. Byte `j + 1` is the first byte handed over in the window of `8·B` cycles that starts on
    the last cycle of byte `j - 1` (for `j = 0`: of the SFD), i.e. while byte `j` is on the wire
    and before its last cycle; after the last byte nothing is handed over in that window. (The
    holding register keeps the first byte it gets; later hand-overs in the same window are
    dropped.) -/
structure FrameHyp (g : Nat → EthIn) (f0 : EthF) (bs : List (BitVec 8)) : Prop where
  en    : (BitVec.extractLsb' 0 1 f0.cfg == 1#1) = true
  fcs   : BitVec.extractLsb' 1 1 f0.cfg = 1#1
  h1    : BitVec.extractLsb' 8 5 f0.cfg ≠ 0#5
  h2    : BitVec.extractLsb' 13 5 f0.cfg ≠ 0#5
  idle  : f0.phase = 0#3
  empty : f0.holdV = 0#1
  ne    : 0 < bs.length
  first : pushOf f0.cfg (g 0) = some (bs.getD 0 0#8)
  next  : ∀ j, j < bs.length →
    firstPush (fun k => pushOf f0.cfg (g (Tq f0.cfg (8 + j) - 1 + k))) (8 * Bc f0.cfg) =
      (if j + 1 < bs.length then some (bs.getD (j + 1) 0#8) else none)

theorem frame_start (g : Nat → EthIn) (f0 : EthF) (bs : List (BitVec 8)) (h : FrameHyp g f0 bs) :
    runF g f0 2 = byteStart f0.cfg 1#3 0#4 0x55#8 0xFFFFFFFF#32 1#1 (bs.getD 0 0#8) := by
  have hf1 : (stepF f0 (g 0)).phase = 0#3 ∧ (stepF f0 (g 0)).holdV = 1#1 ∧
      (stepF f0 (g 0)).hold = bs.getD 0 0#8 ∧ (stepF f0 (g 0)).cfg = f0.cfg := by
    rw [stepF_split']
    simp [stepF, noIn, h.idle, h.empty, h.first, latch]
  rw [show runF g f0 2 = stepF (stepF f0 (g 0)) (g 1) from by rw [runF_succ', runF_succ']; rfl]
  generalize stepF f0 (g 0) = f1 at hf1 ⊢
  obtain ⟨a, b, c, d⟩ := hf1
  rw [stepF_split']
  refine EthF.ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  simp [stepF, noIn, byteStart, a, b, c, d, latch_valid]

/-- A whole byte, start to the next cycle after its last. -/
theorem byte_full (g : Nat → EthIn) (cfg : BitVec 18) (P : BitVec 3) (m : BitVec 4) (x : BitVec 8)
    (c : BitVec 32) (V : BitVec 1) (H : BitVec 8) (he : (BitVec.extractLsb' 0 1 cfg == 1#1) = true)
    (hp : P = 1#3 ∨ P = 2#3 ∨ P = 3#3) (h1 : BitVec.extractLsb' 8 5 cfg ≠ 0#5)
    (h2 : BitVec.extractLsb' 13 5 cfg ≠ 0#5) :
    runF g (byteStart cfg P m x c V H) (8 * Bc cfg) =
      stepF (byteLast cfg P m (x >>> 7) (crcIf P c x 7)
        (latchRun (V, H) (fun k => pushOf cfg (g k)) (8 * Bc cfg - 1)).1
        (latchRun (V, H) (fun k => pushOf cfg (g k)) (8 * Bc cfg - 1)).2) (g (8 * Bc cfg - 1)) := by
  have hB : 1 ≤ Bc cfg := B_pos (byteStart cfg P m x c V H) h1
  rw [show 8 * Bc cfg = (8 * Bc cfg - 1) + 1 by omega, runF_succ',
    (byte_run g cfg P m x c V H he hp h1 h2).2]
  simp only [Nat.add_sub_cancel]

theorem bv4_succ (q : Nat) (hq : q < 15) : BitVec.ofNat 4 q + 1#4 = BitVec.ofNat 4 (q + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem bv4_ne (q n : Nat) (hq : q < 16) (hn : n < 16) (h : q ≠ n) :
    BitVec.ofNat 4 q ≠ BitVec.ofNat 4 n := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- The preamble: byte `q ≤ 7` starts on cycle `Tq q` with `0x55` (`0xD5` for the SFD), the CRC
    preset to all ones and the first data byte waiting. -/
theorem frame_pre (g : Nat → EthIn) (f0 : EthF) (bs : List (BitVec 8)) (h : FrameHyp g f0 bs)
    (q : Nat) (hq : q ≤ 7) :
    runF g f0 (Tq f0.cfg q) =
      byteStart f0.cfg 1#3 (BitVec.ofNat 4 q) (if q = 7 then 0xD5#8 else 0x55#8) 0xFFFFFFFF#32 1#1
        (bs.getD 0 0#8) := by
  induction q with
  | zero => simpa [Tq] using frame_start g f0 bs h
  | succ q ih =>
    rw [show Tq f0.cfg (q + 1) = Tq f0.cfg q + 8 * Bc f0.cfg by simp only [Tq]; rw [Nat.succ_mul]; omega,
      runF_add, ih (by omega), byte_full _ _ _ _ _ _ _ _ h.en (Or.inl rfl) h.h1 h.h2,
      latchRun_valid, end_pre _ _ _ _ _ _ _ (bv4_ne q 7 (by omega) (by omega) (by omega)),
      latch_valid, bv4_succ q (by omega)]
    congr 1
    by_cases h6 : q = 6
    · subst h6; simp
    · rw [if_neg (bv4_ne q 6 (by omega) (by omega) h6), if_neg (by omega)]

theorem latch_window (g : Nat → EthIn) (cfg : BitVec 18) (H : BitVec 8) (T n : Nat) (hT : 1 ≤ T) :
    latchRun (latch (0#1, H) (pushOf cfg (g (T - 1)))) (fun k => pushOf cfg (g (k + T))) n =
      latchRun (0#1, H) (fun k => pushOf cfg (g (T - 1 + k))) (n + 1) := by
  rw [Nat.add_comm n 1, latchRun_add]
  simp only [latchRun, Nat.add_zero]
  congr 1
  funext k
  rw [show T - 1 + (k + 1) = k + T by omega]

theorem crcByte_eq (c : BitVec 32) (x : BitVec 8) :
    ethCrcStep (crcIf 2#3 c x 7) (BitVec.extractLsb' 0 1 (x >>> 7)) = crcByte c x := by
  simp [crcIf, crcByte, crcBits, bit0_ushift]

theorem foldl_take_succ (bs : List (BitVec 8)) (c : BitVec 32) (j : Nat) (hj : j < bs.length) :
    (bs.take (j + 1)).foldl crcByte c = crcByte ((bs.take j).foldl crcByte c) (bs.getD j 0#8) := by
  rw [List.take_succ, List.foldl_append, List.getElem?_eq_getElem hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem Tq_succ (cfg : BitVec 18) (q : Nat) : Tq cfg (q + 1) = Tq cfg q + 8 * Bc cfg := by
  simp only [Tq]; rw [Nat.succ_mul]; omega

/-- The data: byte `j` starts on cycle `Tq (8 + j)` with the CRC over bytes `0 … j-1`, and the
    holding register empty but for what the lanes hand over on the cycle before. -/
theorem frame_data (g : Nat → EthIn) (f0 : EthF) (bs : List (BitVec 8)) (h : FrameHyp g f0 bs)
    (j : Nat) (hj : j < bs.length) : ∃ H',
    runF g f0 (Tq f0.cfg (8 + j)) =
      byteStart f0.cfg 2#3 0#4 (bs.getD j 0#8) ((bs.take j).foldl crcByte 0xFFFFFFFF#32)
        (latch (0#1, H') (pushOf f0.cfg (g (Tq f0.cfg (8 + j) - 1)))).1
        (latch (0#1, H') (pushOf f0.cfg (g (Tq f0.cfg (8 + j) - 1)))).2 := by
  have hB : 1 ≤ Bc f0.cfg := B_pos f0 h.h1
  induction j with
  | zero =>
    refine ⟨bs.getD 0 0#8, ?_⟩
    rw [show 8 + 0 = 7 + 1 from rfl, Tq_succ, runF_add, frame_pre g f0 bs h 7 (by omega),
      byte_full _ _ _ _ _ _ _ _ h.en (Or.inl rfl) h.h1 h.h2, latchRun_valid]
    simp only [if_pos]
    rw [show BitVec.ofNat 4 7 = 7#4 from rfl, end_sfd]
    simp only [crcIf, List.take_zero, List.foldl_nil]
    rw [show 8 * Bc f0.cfg - 1 + Tq f0.cfg 7 = Tq f0.cfg 7 + 8 * Bc f0.cfg - 1 by omega]
    rfl
  | succ j ih =>
    obtain ⟨H', e⟩ := ih (by omega)
    refine ⟨bs.getD (j + 1) 0#8, ?_⟩
    have hT : 1 ≤ Tq f0.cfg (8 + j) := by simp only [Tq]; omega
    rw [show 8 + (j + 1) = (8 + j) + 1 by omega, Tq_succ, runF_add, e,
      byte_full _ _ _ _ _ _ _ _ h.en (Or.inr (Or.inl rfl)) h.h1 h.h2,
      latch_window g f0.cfg H' _ _ hT,
      show 8 * Bc f0.cfg - 1 + 1 = 8 * Bc f0.cfg by omega, latchRun_empty, h.next j (by omega),
      if_pos hj]
    simp only
    rw [end_data_next, crcByte_eq, ← foldl_take_succ bs _ j (by omega)]
    rw [show 8 * Bc f0.cfg - 1 + Tq f0.cfg (8 + j) = Tq f0.cfg (8 + j) + 8 * Bc f0.cfg - 1 by omega]

theorem fcs_sh (C : BitVec 32) (n : Nat) (hn : n ≤ 24) :
    ~~~(BitVec.extractLsb' 0 8 (C >>> n)) = BitVec.extractLsb' n 8 (~~~C) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  simp [hj]; omega

theorem fcs_crc (C : BitVec 32) (n : Nat) :
    0#8 ++ BitVec.extractLsb' 8 24 (C >>> n) = C >>> (n + 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight]
  by_cases h : j < 24
  · rw [if_pos h, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
    simp only [h, decide_true, Bool.true_and]
    congr 1; omega
  · rw [if_neg h, BitVec.getLsbD_zero]
    exact (BitVec.getLsbD_of_ge C _ (by omega)).symm

/-- The FCS: byte `m ≤ 3` of the FCS starts on cycle `Tq (8 + n + m)` carrying byte `m` of
    `crc32 bs` (least significant first). -/
theorem frame_fcs (g : Nat → EthIn) (f0 : EthF) (bs : List (BitVec 8)) (h : FrameHyp g f0 bs)
    (m : Nat) (hm : m ≤ 3) : ∃ V H,
    runF g f0 (Tq f0.cfg (8 + bs.length + m)) =
      byteStart f0.cfg 3#3 (BitVec.ofNat 4 m) (BitVec.extractLsb' (8 * m) 8 (crc32 bs))
        (bs.foldl crcByte 0xFFFFFFFF#32 >>> (8 * m + 8)) V H := by
  have hB : 1 ≤ Bc f0.cfg := B_pos f0 h.h1
  induction m with
  | zero =>
    have hn := h.ne
    obtain ⟨H', e⟩ := frame_data g f0 bs h (bs.length - 1) (by omega)
    have hT : 1 ≤ Tq f0.cfg (8 + (bs.length - 1)) := by simp only [Tq]; omega
    rw [show 8 + bs.length + 0 = (8 + (bs.length - 1)) + 1 by omega, Tq_succ, runF_add, e,
      byte_full _ _ _ _ _ _ _ _ h.en (Or.inr (Or.inl rfl)) h.h1 h.h2,
      latch_window g f0.cfg H' _ _ hT,
      show 8 * Bc f0.cfg - 1 + 1 = 8 * Bc f0.cfg by omega, latchRun_empty,
      h.next (bs.length - 1) (by omega), if_neg (by omega)]
    simp only
    rw [end_data_last _ _ _ _ _ h.fcs, crcByte_eq, ← foldl_take_succ bs _ _ (by omega),
      show bs.length - 1 + 1 = bs.length by omega, List.take_length,
]
    exact ⟨_, _, by
      rw [crc32, show 8 * 0 = 0 from rfl, show 8 * 0 + 8 = 0 + 8 from rfl, ← fcs_crc,
        ← fcs_sh _ 0 (by omega), BitVec.ushiftRight_zero]⟩
  | succ m ih =>
    obtain ⟨V, H, e⟩ := ih (by omega)
    rw [show 8 + bs.length + (m + 1) = (8 + bs.length + m) + 1 by omega, Tq_succ, runF_add, e,
      byte_full _ _ _ _ _ _ _ _ h.en (Or.inr (Or.inr rfl)) h.h1 h.h2,
      end_fcs _ _ _ _ _ _ _ (bv4_ne m 3 (by omega) (by omega) (by omega)), bv4_succ m (by omega)]
    simp only [crcIf, show (3#3 = 2#3) = False by decide, if_false]
    rw [fcs_sh _ _ (by omega), fcs_crc, crc32,
      show 8 * m + 8 = 8 * (m + 1) by omega]
    exact ⟨_, _, rfl⟩

/-! ## End of frame: TP_IDL -/

theorem idl_count (f : EthF) (i : EthIn) (hp : f.phase = 4#3) (hc : f.cnt ≠ 0#5) :
    (stepF f i).phase = 4#3 ∧ (stepF f i).cfg = f.cfg ∧ (stepF f i).byteN = f.byteN ∧
      (stepF f i).half = f.half ∧ (stepF f i).cnt = f.cnt - 1#5 := by
  have hc' : (f.cnt == 0#5) = false := by simpa using hc
  simp [stepF, hp, hc']

theorem idl_tick (f : EthF) (i : EthIn) (hp : f.phase = 4#3) (hc : f.cnt = 0#5)
    (hn : f.byteN ≠ 4#4) :
    (stepF f i).phase = 4#3 ∧ (stepF f i).cfg = f.cfg ∧ (stepF f i).byteN = f.byteN + 1#4 ∧
      (stepF f i).half = ~~~f.half ∧
      (stepF f i).cnt = (if f.half = 0#1 then f.h2 - 1#5 else f.h1 - 1#5) := by
  have hn' : (f.byteN == 4#4) = false := by simpa using hn
  rcases bv1_cases f.half with hh | hh <;> simp [stepF, EthF.h1, EthF.h2, hp, hc, hn', hh]

theorem idl_done (f : EthF) (i : EthIn) (hp : f.phase = 4#3) (hc : f.cnt = 0#5)
    (hn : f.byteN = 4#4) : (stepF f i).phase = 5#3 := by
  simp [stepF, hp, hc, hn]

theorem idl_run (g : Nat → EthIn) (f : EthF) (hp : f.phase = 4#3) (k : Nat)
    (hk : k ≤ f.cnt.toNat) :
    (runF g f k).phase = 4#3 ∧ (runF g f k).cfg = f.cfg ∧ (runF g f k).byteN = f.byteN ∧
      (runF g f k).half = f.half ∧ (runF g f k).cnt.toNat = f.cnt.toNat - k := by
  induction k with
  | zero => exact ⟨hp, rfl, rfl, rfl, by simp only [Nat.sub_zero]; rfl⟩
  | succ k ih =>
    obtain ⟨a, b, c, d, e⟩ := ih (by omega)
    have hc : (runF g f k).cnt ≠ 0#5 := by
      intro h; rw [h] at e; simp at e; omega
    obtain ⟨a', b', c', d', e'⟩ := idl_count (runF g f k) (g k) a hc
    rw [runF_succ']
    refine ⟨a', b'.trans b, c'.trans c, d'.trans d, ?_⟩
    rw [e', sub_one_toNat _ hc, e]; omega

/-- Half-bit length (in cycles) of the TP_IDL half `hf`. -/
def hlen (cfg : BitVec 18) (hf : BitVec 1) : Nat :=
  if hf = 0#1 then (BitVec.extractLsb' 8 5 cfg).toNat else (BitVec.extractLsb' 13 5 cfg).toNat

/-- TP_IDL, `n` half-bits in, in half `hf`, at the start of the half. -/
structure IdlAt (cfg : BitVec 18) (n : BitVec 4) (hf : BitVec 1) (f : EthF) : Prop where
  phase : f.phase = 4#3
  cf    : f.cfg = cfg
  byteN : f.byteN = n
  half  : f.half = hf
  cnt   : f.cnt.toNat = hlen cfg hf - 1

theorem idl_seg (g : Nat → EthIn) (cfg : BitVec 18) (n : BitVec 4) (hf : BitVec 1) (f : EthF)
    (h : IdlAt cfg n hf f) (hn : n ≠ 4#4) (h1 : BitVec.extractLsb' 8 5 cfg ≠ 0#5)
    (h2 : BitVec.extractLsb' 13 5 cfg ≠ 0#5) :
    (∀ k, k < hlen cfg hf → (runF g f k).phase = 4#3 ∧ (runF g f k).cfg = cfg) ∧
      IdlAt cfg (n + 1#4) (~~~hf) (runF g f (hlen cfg hf)) := by
  have hpos : 1 ≤ hlen cfg hf := by
    unfold hlen
    have a : (BitVec.extractLsb' 8 5 cfg).toNat ≠ 0 := fun e => h1 (BitVec.eq_of_toNat_eq (by simp [e]))
    have b : (BitVec.extractLsb' 13 5 cfg).toNat ≠ 0 := fun e => h2 (BitVec.eq_of_toNat_eq (by simp [e]))
    split <;> omega
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨a, b, -⟩ := idl_run g f h.phase k (by rw [h.cnt]; omega)
    exact ⟨a, b.trans h.cf⟩
  · obtain ⟨a, b, c, d, e⟩ := idl_run g f h.phase (hlen cfg hf - 1) (by rw [h.cnt]; exact Nat.le_refl _)
    have hc : (runF g f (hlen cfg hf - 1)).cnt = 0#5 := by
      apply BitVec.eq_of_toNat_eq; rw [e, h.cnt]; simp
    have hn' : (runF g f (hlen cfg hf - 1)).byteN ≠ 4#4 := by rw [c, h.byteN]; exact hn
    obtain ⟨a', b', c', d', e'⟩ := idl_tick _ (g (hlen cfg hf - 1)) a hc hn'
    rw [show hlen cfg hf = hlen cfg hf - 1 + 1 by omega, runF_succ']
    refine ⟨a', b'.trans (b.trans h.cf), by rw [c', c, h.byteN], by rw [d', d, h.half], ?_⟩
    rw [e', d, h.half, EthF.h1, EthF.h2, b, h.cf]
    rcases bv1_cases hf with hh | hh <;> subst hh
    · rw [if_pos rfl, sub_one_toNat _ h2]; simp [hlen]
    · rw [if_neg (by decide), sub_one_toNat _ h1]; simp [hlen]

theorem idl_last (g : Nat → EthIn) (cfg : BitVec 18) (f : EthF) (h : IdlAt cfg 4#4 0#1 f)
    (h1 : BitVec.extractLsb' 8 5 cfg ≠ 0#5) :
    (∀ k, k < hlen cfg 0#1 → (runF g f k).phase = 4#3 ∧ (runF g f k).cfg = cfg) ∧
      (runF g f (hlen cfg 0#1)).phase = 5#3 := by
  have hpos : 1 ≤ hlen cfg 0#1 := by
    have a : (BitVec.extractLsb' 8 5 cfg).toNat ≠ 0 := fun e => h1 (BitVec.eq_of_toNat_eq (by simp [e]))
    simp only [hlen, if_pos]; omega
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨a, b, -⟩ := idl_run g f h.phase k (by rw [h.cnt]; omega)
    exact ⟨a, b.trans h.cf⟩
  · obtain ⟨a, b, c, d, e⟩ := idl_run g f h.phase (hlen cfg 0#1 - 1) (by rw [h.cnt]; exact Nat.le_refl _)
    have hc : (runF g f (hlen cfg 0#1 - 1)).cnt = 0#5 := by
      apply BitVec.eq_of_toNat_eq; rw [e, h.cnt]; simp
    rw [show hlen cfg 0#1 = hlen cfg 0#1 - 1 + 1 by omega, runF_succ']
    exact idl_done _ _ a hc (c.trans h.byteN)

theorem chain (P : EthF → Prop) (g : Nat → EthIn) (f : EthF) (a b : Nat)
    (hA : ∀ k, k < a → P (runF g f k))
    (hB : ∀ k, k < b → P (runF (fun k => g (k + a)) (runF g f a) k)) :
    ∀ k, k < a + b → P (runF g f k) := by
  intro k hk
  by_cases h : k < a
  · exact hA k h
  · rw [show k = a + (k - a) by omega, runF_add]; exact hB _ (by omega)

theorem idl_step (cfg : BitVec 18) (n : BitVec 4) (hf : BitVec 1) (L : Nat) (Q : EthF → Prop)
    (h1 : BitVec.extractLsb' 8 5 cfg ≠ 0#5) (h2 : BitVec.extractLsb' 13 5 cfg ≠ 0#5)
    (hn : n ≠ 4#4)
    (hT : ∀ g f, IdlAt cfg (n + 1#4) (~~~hf) f →
      (∀ k, k < L → (runF g f k).phase = 4#3 ∧ (runF g f k).cfg = cfg) ∧ Q (runF g f L)) :
    ∀ g f, IdlAt cfg n hf f →
      (∀ k, k < hlen cfg hf + L → (runF g f k).phase = 4#3 ∧ (runF g f k).cfg = cfg) ∧
        Q (runF g f (hlen cfg hf + L)) := by
  intro g f h
  have s := idl_seg g cfg n hf f h hn h1 h2
  have t := hT (fun k => g (k + hlen cfg hf)) _ s.2
  refine ⟨chain (fun x => x.phase = 4#3 ∧ x.cfg = cfg) g f _ _ s.1 t.1, ?_⟩
  rw [runF_add]; exact t.2

/-- TP_IDL length in cycles: `3·h1 + 2·h2`. -/
abbrev idlLen (cfg : BitVec 18) : Nat :=
  hlen cfg 0#1 + (hlen cfg 1#1 + (hlen cfg 0#1 + (hlen cfg 1#1 + hlen cfg 0#1)))

theorem idlLen_eq (cfg : BitVec 18) :
    idlLen cfg = 3 * (BitVec.extractLsb' 8 5 cfg).toNat + 2 * (BitVec.extractLsb' 13 5 cfg).toNat := by
  simp only [idlLen, hlen]; simp; omega

/-- **TP_IDL.** From its first cycle the block holds TX+ high for `3·h1 + 2·h2` cycles, then
    releases the pins (phase 5). -/
theorem idl_all (g : Nat → EthIn) (cfg : BitVec 18) (f : EthF) (h : IdlAt cfg 0#4 0#1 f)
    (h1 : BitVec.extractLsb' 8 5 cfg ≠ 0#5) (h2 : BitVec.extractLsb' 13 5 cfg ≠ 0#5) :
    (∀ k, k < idlLen cfg → (runF g f k).phase = 4#3 ∧ (runF g f k).cfg = cfg) ∧
      (runF g f (idlLen cfg)).phase = 5#3 := by
  let Q : EthF → Prop := fun x => x.phase = 5#3
  have t4 : ∀ g f, IdlAt cfg (3#4 + 1#4) (~~~1#1) f →
      (∀ k, k < hlen cfg 0#1 → (runF g f k).phase = 4#3 ∧ (runF g f k).cfg = cfg) ∧
        Q (runF g f (hlen cfg 0#1)) := fun g f h => idl_last g cfg f h h1
  have t3 := idl_step cfg 3#4 1#1 _ Q h1 h2 (by decide) t4
  have t2 := idl_step cfg 2#4 0#1 _ Q h1 h2 (by decide) t3
  have t1 := idl_step cfg 1#4 1#1 _ Q h1 h2 (by decide) t2
  exact idl_step cfg 0#4 0#1 _ Q h1 h2 (by decide) t1 g f h

/-! ## The whole frame -/

theorem frameBytes_length (bs : List (BitVec 8)) : (frameBytes bs).length = 12 + bs.length := by
  simp [frameBytes, fcsBytes]; omega

theorem fb_pre (bs : List (BitVec 8)) (q : Nat) (hq : q < 8) :
    (frameBytes bs).getD q 0#8 = if q = 7 then 0xD5#8 else 0x55#8 := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [frameBytes, List.getD_eq_getElem?_getD]

theorem getD_app {α : Type} (l1 l2 : List α) (m : Nat) (d : α) :
    (l1 ++ l2).getD (l1.length + m) d = l2.getD m d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem fb_data (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length) :
    (frameBytes bs).getD (8 + j) 0#8 = bs.getD j 0#8 := by
  rw [frameBytes, List.append_assoc, show 8 + j = [0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x55#8,
    0x55#8, 0xD5#8].length + j from rfl, getD_app]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem fb_fcs (bs : List (BitVec 8)) (m : Nat) (hm : m < 4) :
    (frameBytes bs).getD (8 + bs.length + m) 0#8 = BitVec.extractLsb' (8 * m) 8 (crc32 bs) := by
  rw [frameBytes, List.append_assoc, show 8 + bs.length + m = [0x55#8, 0x55#8, 0x55#8, 0x55#8,
    0x55#8, 0x55#8, 0x55#8, 0xD5#8].length + (bs.length + m) by simp; omega, getD_app, getD_app]
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

/-- Every byte of the frame starts on its cycle, carrying the frame byte. -/
theorem frame_byte (g : Nat → EthIn) (f0 : EthF) (bs : List (BitVec 8)) (h : FrameHyp g f0 bs)
    (q : Nat) (hq : q < 12 + bs.length) : ∃ P m c V H, (P = 1#3 ∨ P = 2#3 ∨ P = 3#3) ∧
    runF g f0 (Tq f0.cfg q) = byteStart f0.cfg P m ((frameBytes bs).getD q 0#8) c V H := by
  by_cases h8 : q < 8
  · exact ⟨_, _, _, _, _, Or.inl rfl, by rw [frame_pre g f0 bs h q (by omega), fb_pre bs q h8]⟩
  by_cases hd : q < 8 + bs.length
  · obtain ⟨H', e⟩ := frame_data g f0 bs h (q - 8) (by omega)
    rw [show 8 + (q - 8) = q by omega] at e
    exact ⟨_, _, _, _, _, Or.inr (Or.inl rfl), by
      rw [e, show q = 8 + (q - 8) by omega, fb_data bs (q - 8) (by omega),
        show 8 + (q - 8) - 8 = q - 8 by omega]⟩
  · obtain ⟨V, H, e⟩ := frame_fcs g f0 bs h (q - 8 - bs.length) (by omega)
    rw [show 8 + bs.length + (q - 8 - bs.length) = q by omega] at e
    exact ⟨_, _, _, _, _, Or.inr (Or.inr rfl), by
      rw [e, show q = 8 + bs.length + (q - 8 - bs.length) by omega,
        fb_fcs bs _ (by omega), show 8 + bs.length + (q - 8 - bs.length) - 8 - bs.length =
          q - 8 - bs.length by omega]⟩

/-- After the last FCS byte the block is in TP_IDL. -/
theorem frame_idl (g : Nat → EthIn) (f0 : EthF) (bs : List (BitVec 8)) (h : FrameHyp g f0 bs) :
    IdlAt f0.cfg 0#4 0#1 (runF g f0 (Tq f0.cfg (12 + bs.length))) := by
  obtain ⟨V, H, e⟩ := frame_fcs g f0 bs h 3 (by omega)
  rw [show 12 + bs.length = (8 + bs.length + 3) + 1 by omega, Tq_succ, runF_add, e,
    byte_full _ _ _ _ _ _ _ _ h.en (Or.inr (Or.inr rfl)) h.h1 h.h2]
  obtain ⟨a, b, c, d, e⟩ := end_fcs_last f0.cfg _ _ _ _
    (g (8 * Bc f0.cfg - 1 + Tq f0.cfg (8 + bs.length + 3)))
  refine ⟨a, b, c, d, ?_⟩
  rw [show BitVec.ofNat 4 3 = 3#4 from rfl] at *
  rw [e, sub_one_toNat _ h.h1]; simp [hlen]

theorem frame_cycle1 (g : Nat → EthIn) (f0 : EthF) (bs : List (BitVec 8)) (h : FrameHyp g f0 bs) :
    (runF g f0 1).phase = 0#3 := by
  show (stepF f0 (g 0)).phase = 0#3
  simp [stepF, h.idle, h.empty]

/-- **Whole-frame emission (fields).** Under the hand-over hypothesis, with `B = h1 + h2` the
    bit period and `N = 12 + |bs|` the number of bytes on the wire:
    * the pins are released on cycles 0 and 1;
    * byte `q` of `frameBytes bs` = 7×`0x55`, `0xD5`, `bs`, `crc32 bs` (LSB first) is on TX+ from
      cycle `2 + q·8·B`, bit `i` (LSB first) in cycles `i·B … i·B + B - 1` after that, as
      `~b` for `h1` cycles then `b` for `h2` cycles, with the pins driven;
    * then TX+ is held high (TP_IDL) for `3·h1 + 2·h2` cycles with the pins driven;
    * then the block releases the pins. -/
theorem frame_emission (g : Nat → EthIn) (f0 : EthF) (bs : List (BitVec 8)) (h : FrameHyp g f0 bs) :
    (∀ k, k < 2 → activeF (runF g f0 k) = false) ∧
    (∀ q, q < (frameBytes bs).length → ∀ i, i < 8 → ∀ k, k < Bc f0.cfg →
      lineF (runF g f0 (Tq f0.cfg q + i * Bc f0.cfg + k)) =
        lvl f0.cfg (BitVec.extractLsb' i 1 ((frameBytes bs).getD q 0#8)) k ∧
      activeF (runF g f0 (Tq f0.cfg q + i * Bc f0.cfg + k)) = true) ∧
    (∀ k, k < idlLen f0.cfg →
      lineF (runF g f0 (Tq f0.cfg (frameBytes bs).length + k)) = 1#1 ∧
      activeF (runF g f0 (Tq f0.cfg (frameBytes bs).length + k)) = true) ∧
    activeF (runF g f0 (Tq f0.cfg (frameBytes bs).length + idlLen f0.cfg)) = false := by
  have hI := idl_all (fun k => g (k + Tq f0.cfg (12 + bs.length))) f0.cfg _ (frame_idl g f0 bs h)
    h.h1 h.h2
  rw [frameBytes_length]
  refine ⟨fun k hk => ?_, fun q hq i hi k hk => ?_, fun k hk => ?_, ?_⟩
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · simp [activeF, runF, h.idle]
    · simp [activeF, frame_cycle1 g f0 bs h]
  · obtain ⟨P, m, c, V, H, hp, e⟩ := frame_byte g f0 bs h q hq
    rw [Nat.add_assoc, runF_add, e]
    exact (byte_run _ f0.cfg P m _ c V H h.en hp h.h1 h.h2).1 i hi k hk
  · rw [runF_add]
    obtain ⟨a, b⟩ := hI.1 k hk
    refine ⟨by simp [lineF, a], ?_⟩
    simp only [activeF, EthF.en, a, b]
    simpa using h.en
  · rw [runF_add]
    simp [activeF, hI.2]

/-! ## The hand-over as a schedule -/

theorem firstPush_none (ps : Nat → Option (BitVec 8)) (n : Nat) (h : ∀ k, k < n → ps k = none) :
    firstPush ps n = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [firstPush, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem firstPush_some (ps : Nat → Option (BitVec 8)) (a n : Nat) (d : BitVec 8)
    (hb : ∀ k, k < a → ps k = none) (ha : ps a = some d) (hn : a < n) : firstPush ps n = some d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a < n
    · simp only [firstPush, ih h]
    · have : a = n := by omega
      subst this
      simp only [firstPush, firstPush_none ps a hb, ha]

/-- **Hand-over as a schedule.** The same block assumptions as `FrameHyp`, and the lanes hand
    over byte `j` on cycle `s j` and on no other cycle: `s 0 = 0`, and byte `j + 1` while byte `j`
    is on the wire, before its last cycle (`Tq (8 + j) - 1 ≤ s (j + 1) < Tq (9 + j) - 1`). -/
structure SchedHyp (g : Nat → EthIn) (f0 : EthF) (bs : List (BitVec 8)) (s : Nat → Nat) : Prop where
  en    : (BitVec.extractLsb' 0 1 f0.cfg == 1#1) = true
  fcs   : BitVec.extractLsb' 1 1 f0.cfg = 1#1
  h1    : BitVec.extractLsb' 8 5 f0.cfg ≠ 0#5
  h2    : BitVec.extractLsb' 13 5 f0.cfg ≠ 0#5
  idle  : f0.phase = 0#3
  empty : f0.holdV = 0#1
  ne    : 0 < bs.length
  s0    : s 0 = 0
  win   : ∀ j, j + 1 < bs.length →
    Tq f0.cfg (8 + j) - 1 ≤ s (j + 1) ∧ s (j + 1) < Tq f0.cfg (9 + j) - 1
  push  : ∀ j, j < bs.length → pushOf f0.cfg (g (s j)) = some (bs.getD j 0#8)
  quiet : ∀ k, (∀ j, j < bs.length → s j ≠ k) → pushOf f0.cfg (g k) = none

theorem SchedHyp.frame {g : Nat → EthIn} {f0 : EthF} {bs : List (BitVec 8)} {s : Nat → Nat}
    (h : SchedHyp g f0 bs s) : FrameHyp g f0 bs := by
  have hB : 1 ≤ Bc f0.cfg := B_pos f0 h.h1
  -- every scheduled byte up to `j` comes before window `j`, every one after `j + 1` after it
  have before : ∀ j i, i ≤ j → i < bs.length → s i < Tq f0.cfg (8 + j) - 1 := by
    intro j i hij hi
    cases i with
    | zero => rw [h.s0]; simp only [Tq]; omega
    | succ i =>
      have := (h.win i hi).2
      have : Tq f0.cfg (9 + i) ≤ Tq f0.cfg (8 + j) := by
        simp only [Tq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      omega
  have after : ∀ j i, j + 2 ≤ i → i < bs.length → Tq f0.cfg (9 + j) - 1 ≤ s i := by
    intro j i hij hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have := (h.win i' hi).1
    have : Tq f0.cfg (9 + j) ≤ Tq f0.cfg (8 + i') := by
      simp only [Tq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    omega
  have hTs : ∀ j, Tq f0.cfg (9 + j) - 1 = Tq f0.cfg (8 + j) - 1 + 8 * Bc f0.cfg := by
    intro j; simp only [Tq]; rw [show 9 + j = (8 + j) + 1 by omega, Nat.succ_mul]; omega
  refine ⟨h.en, h.fcs, h.h1, h.h2, h.idle, h.empty, h.ne, ?_, fun j hj => ?_⟩
  · have := h.push 0 h.ne; rw [h.s0] at this; exact this
  · by_cases hn : j + 1 < bs.length
    · rw [if_pos hn]
      have hw := h.win j hn
      apply firstPush_some _ (s (j + 1) - (Tq f0.cfg (8 + j) - 1))
      · intro k hk
        apply h.quiet
        intro i hi he
        by_cases hij : i ≤ j
        · have := before j i hij hi; omega
        · by_cases hi1 : i = j + 1
          · subst hi1; omega
          · have := after j i (by omega) hi; have := hTs j; omega
      · rw [show Tq f0.cfg (8 + j) - 1 + (s (j + 1) - (Tq f0.cfg (8 + j) - 1)) = s (j + 1) by omega]
        exact h.push _ hn
      · rw [hTs] at hw; omega
    · rw [if_neg hn]
      apply firstPush_none
      intro k hk
      apply h.quiet
      intro i hi he
      have := before j i (by omega) hi
      omega

end Plumb.Proofs.EthTx
