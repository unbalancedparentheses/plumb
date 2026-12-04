import Plumb.Timing.Check
import Plumb.Timing.Arith

/-!
# Soundness of the receiver checker (`Plumb.Timing.RxSound`)

`checkRx_sound`: for **every** program `rom` and contract `c`, if `checkRx rom c = true` then
for every bit period `P = a/b` in `[c.pLo, c.pHi]`, every start phase `u/v ∈ [0, 1)`, every data
sequence and every lane state at the loop head, a line carrying one frame (and anything after
it) makes the lane

1. issue `INBIT` on the line pin exactly at the checker's sample cycles before `W`, with sample
   `k` reading data bit `k` (the carry after the cycle);
2. be back at its loop head, idle and armed (`prevInPin` high), on the cycle `D` the next frame's
   START edge would be detected if it followed back to back: `D` is the first cycle in cell
   `1 + nData + nStop`.

Because (2) is exactly the theorem's precondition, applying it again at `D` (with the input
shifted, `runF_add`) covers any stream of back-to-back frames.
-/

namespace Plumb.Timing

open Plumb.Spec Plumb.Firmware

/-- The receiver's loop head: about to issue the head instruction, having seen the line high. -/
def RxReady (pin : BitVec 2) (head : BitVec 6) (s : LaneState) : Prop :=
  s.pc = head ∧ s.delay = 0#8 ∧ getBit4 s.prevInPin pin = 1#1

/-- Line level in bit cell `j` of a frame: START low, data bit `j - 1`, then STOP high. -/
def frameBit (nData : Nat) (data : Nat → BitVec 1) (j : Nat) : BitVec 1 :=
  if j = 0 then 0#1 else if j ≤ nData then data (j - 1) else 1#1

theorem frameBit_zero (n : Nat) (data : Nat → BitVec 1) : frameBit n data 0 = 0#1 := rfl

theorem frameBit_data {n k : Nat} (data : Nat → BitVec 1) (hk : k < n) :
    frameBit n data (k + 1) = data k := by
  simp [frameBit, show k + 1 ≤ n by omega]

theorem frameBit_stop {n j : Nat} (data : Nat → BitVec 1) (hj : n < j) :
    frameBit n data j = 1#1 := by
  simp [frameBit, show j ≠ 0 by omega, show ¬ j ≤ n by omega]

/-! ## Small lemmas -/

theorem allIdx_get {f : Nat → Nat → Bool} :
    ∀ (k0 : Nat) (l : List Nat) (j x : Nat), allIdx f k0 l = true → l[j]? = some x →
      f (k0 + j) x = true
  | _, [], _, _, _, h => by simp at h
  | k0, y :: ys, j, x, h, hx => by
    simp only [allIdx, Bool.and_eq_true] at h
    cases j with
    | zero => simp at hx; subst hx; simpa using h.1
    | succ j =>
      simp only [List.getElem?_cons_succ] at hx
      have := allIdx_get (k0 + 1) ys j x h.2 hx
      rwa [show k0 + 1 + j = k0 + (j + 1) by omega] at this

/-- The first point at or after `W` where `P` holds, given one at `W + n`. -/
theorem exists_first (P : Nat → Prop) [DecidablePred P] :
    ∀ (W n : Nat), P (W + n) → ∃ j, j ≤ n ∧ P (W + j) ∧ ∀ i, i < j → ¬ P (W + i)
  | W, 0, h => ⟨0, Nat.le_refl _, h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | W, n + 1, h => by
    by_cases h0 : P (W + 0)
    · exact ⟨0, Nat.zero_le _, h0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    · obtain ⟨j, hj, hp, hlt⟩ := exists_first P (W + 1) n (by rwa [Nat.add_assoc, Nat.add_comm 1 n])
      refine ⟨j + 1, by omega, by rwa [Nat.add_assoc, Nat.add_comm 1 j] at hp, fun i hi => ?_⟩
      cases i with
      | zero => exact h0
      | succ i =>
        have := hlt i (by omega)
        rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

theorem isWaitOn_op {cond pin : BitVec 2} {inst : BitVec 16} (h : isWaitOn cond pin inst = true) :
    BitVec.extractLsb' 12 4 inst = Op.WAITPIN := by
  simp only [isWaitOn, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem waitMet_fall {pin : BitVec 2} {inst : BitVec 16} (h : isWaitOn 3#2 pin inst = true)
    (prev cur : BitVec 4) :
    waitMet inst prev cur = (getBit4 prev pin == 1#1 && getBit4 cur pin == 0#1) := by
  simp only [isWaitOn, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨-, hrd⟩, hrs⟩ := h
  simp [waitMet, hrd, hrs]

theorem waitMet_high {pin : BitVec 2} {inst : BitVec 16} (h : isWaitOn 1#2 pin inst = true)
    (prev cur : BitVec 4) : waitMet inst prev cur = (getBit4 cur pin == 1#1) := by
  simp only [isWaitOn, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨-, hrd⟩, hrs⟩ := h
  simp [waitMet, hrd, hrs]

/-- A segment that starts at a `WAITPIN` makes no host-read assumption. -/
theorem firstOk_wait {inst : BitVec 16} {s : LaneState} {i : LaneIn} {byte : BitVec 8}
    (hop : BitVec.extractLsb' 12 4 inst = Op.WAITPIN) (hw : waitMet inst s.prevInPin i.inPin = true) :
    FirstOk inst s i byte :=
  ⟨fun _ => hw, fun h => by rw [hop] at h; exact absurd h (by decide)⟩

theorem analyzeRx_spec {rom : BitVec 6 → BitVec 16} {c : RxContract} {t : RxTiming}
    (h : analyzeRx rom c = some t) :
    isWaitOn 3#2 c.pin (rom c.head) = true ∧
    ∃ tr0 e0 tr1 e1 W L,
      seg rom c.head c.fuel true (topState c.head) = some tr0 ∧ tr0.length = W + 1 ∧
      tr0[W]? = some e0 ∧ e0.delay = 0#8 ∧ isWaitOn 1#2 c.pin (rom e0.pc) = true ∧
      seg rom c.head c.fuel true e0 = some tr1 ∧ tr1.length = L + 1 ∧
      tr1[L]? = some e1 ∧ e1.delay = 0#8 ∧ e1.pc = c.head ∧
      t = { samples := sampleTimes rom c.pin tr0 W, waitHi := W, tail := L } := by
  unfold analyzeRx at h
  split at h
  · rename_i hw
    refine ⟨hw, ?_⟩
    split at h
    · simp at h
    rename_i tr0 htr0
    split at h
    · simp at h
    rename_i e0 he0
    split at h
    · rename_i hc0
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc0
      split at h
      · simp at h
      rename_i tr1 htr1
      split at h
      · simp at h
      rename_i e1 he1
      split at h
      · rename_i hc1
        simp only [Bool.and_eq_true, beq_iff_eq] at hc1
        simp only [Option.some.injEq] at h
        have hl0 : tr0.length = (tr0.length - 1) + 1 := by
          have := (List.getElem?_eq_some_iff.mp he0).1; omega
        have hl1 : tr1.length = (tr1.length - 1) + 1 := by
          have := (List.getElem?_eq_some_iff.mp he1).1; omega
        exact ⟨tr0, e0, tr1, e1, _, _, htr0, hl0, he0, hc0.1.1, hc0.1.2, htr1, hl1, he1, hc1.1,
          hc1.2, h.symm⟩
      · simp at h
    · simp at h
  · simp at h

/-! ## The theorem -/

/-- **Receiver soundness.** See the module doc. Quantified over all programs: the only facts
    about `rom` used are `analyzeRx rom c = some t` and the arithmetic `RxOk c t`. -/
theorem analyzeRx_sound {rom : BitVec 6 → BitVec 16} {c : RxContract} {t : RxTiming}
    (ht : analyzeRx rom c = some t) (hc : RxOk c t)
    {a b u v : Nat} (hb : 0 < b) (huv : u < v)
    (hlo : c.pLo.num * b ≤ a * c.pLo.den) (hhi : a * c.pHi.den ≤ c.pHi.num * b)
    (data : Nat → BitVec 1) (inp : Nat → LaneIn) (s : LaneState)
    (hs : RxReady c.pin c.head s) (D : Nat)
    (hD1 : cellOf a b u v (D - 1) < c.frameLen) (hD2 : c.frameLen ≤ cellOf a b u v D)
    (hline : ∀ d, d < D →
      getBit4 (inp d).inPin c.pin = frameBit c.nData data (cellOf a b u v d)) :
    (∀ k τ, t.samples[k]? = some τ →
      (runF rom inp s τ).delay = 0#8 ∧ isInbitOn c.pin (rom (runF rom inp s τ).pc) = true ∧
      (runF rom inp s (τ + 1)).carry = data k) ∧
    (∀ τ, τ < t.waitHi → (runF rom inp s τ).delay = 0#8 →
      isInbitOn c.pin (rom (runF rom inp s τ).pc) = true → τ ∈ t.samples) ∧
    RxReady c.pin c.head (runF rom inp s D) := by
  obtain ⟨hhead, tr0, e0, tr1, e1, W, L, htr0, hl0, he0, he0d, he0w, htr1, hl1, he1, he1d, he1pc,
    rfl⟩ := analyzeRx_spec ht
  obtain ⟨hbL, hbH, hLL, hstop, -, hL1, hlen, hall, hWd, hWL, hLs⟩ := hc
  simp only at hL1 hlen hall hWd hWL hLs ⊢
  obtain ⟨ha, hba⟩ := period_ge_one hbL hb hLL hlo
  have hav : 0 < a * v := Nat.mul_pos ha (by omega)
  have hF : c.frameLen = 1 + c.nData + c.nStop := rfl
  -- cycle 0 is in the START cell, so D > 0
  have hc0 : cellOf a b u v 0 = 0 := cell_zero ha hba huv
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; omega
    · exact h
  -- the lane can be back at the head in time: W + L ≤ D
  have hWLD : W + L ≤ D := by
    have hlt : cellOf a b u v (W + L - 1) < (c.frameLen - 1) + 1 :=
      cell_lt hbL hb huv hav hlo (by
        rw [show W + L - 1 + 1 = W + L by omega, show c.frameLen - 1 + 1 = c.frameLen by omega]
        exact hWL)
    apply Nat.le_of_not_lt
    intro hlt'
    have := cell_mono (a := a) (b := b) (u := u) (v := v) (show D ≤ W + L - 1 by omega)
    omega
  -- the WAITPIN_HI is reached in the last data cell or later
  have hcW : c.nData ≤ cellOf a b u v W := cell_ge hbH hav hhi hWd
  -- the trace of the first segment describes the lane
  have hA0 := seg_sound (byte := 0#8) c.fuel true (topState c.head) tr0 s inp htr0
    ⟨hs.1, hs.2.1, fun _ => trivial, trivial, fun _ => trivial, fun _ => trivial⟩
    (fun _ => by
      rw [hs.1]
      apply firstOk_wait (isWaitOn_op hhead)
      rw [waitMet_fall hhead, hs.2.2, hline 0 hD0, hc0, frameBit_zero]
      rfl)
  -- samples
  have hsamp : ∀ τ, τ ∈ sampleTimes rom c.pin tr0 W → ∃ aτ, tr0[τ]? = some aτ ∧ τ < W ∧
      (runF rom inp s τ).delay = 0#8 ∧ isInbitOn c.pin (rom (runF rom inp s τ).pc) = true := by
    intro τ hτ
    simp only [sampleTimes, List.mem_filter, List.mem_range] at hτ
    obtain ⟨hτW, hp⟩ := hτ
    cases hx : tr0[τ]? with
    | none => simp [hx] at hp
    | some aτ =>
      simp only [hx, Bool.and_eq_true, beq_iff_eq] at hp
      have hA := hA0 τ aτ hx
      exact ⟨aτ, rfl, hτW, hA.delay.trans hp.1, by rw [hA.pc]; exact hp.2⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) each sample reads its data bit
    intro k τ hk
    obtain ⟨aτ, -, hτW, hd, hin⟩ := hsamp τ (List.mem_of_getElem? hk)
    refine ⟨hd, hin, ?_⟩
    have hkn : k < c.nData := by
      rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
    have hf := allIdx_get 0 _ k τ hall hk
    simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hf
    have hge : k + 1 ≤ cellOf a b u v τ := cell_ge hbH hav hhi hf.1
    have hlt : cellOf a b u v τ < (k + 1) + 1 := cell_lt hbL hb huv hav hlo hf.2
    simp only [isInbitOn, Bool.and_eq_true, beq_iff_eq] at hin
    rw [runF_succ', stepIn_inbit_carry rom _ _ hd hin.1, hin.2, hline τ (by omega),
      show cellOf a b u v τ = k + 1 by omega, frameBit_data data hkn]
  · -- (2) no other sample of the line pin before the WAITPIN_HI
    intro τ hτ hd hin
    have hlt : τ < tr0.length := by omega
    have hx := List.getElem?_eq_getElem hlt
    have hA := hA0 τ _ hx
    simp only [sampleTimes, List.mem_filter, List.mem_range]
    refine ⟨hτ, ?_⟩
    rw [hx]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨hA.delay.symm.trans hd, by rw [← hA.pc]; exact hin⟩
  · -- (3) back at the head, armed, on cycle D
    -- the cycle D - L is in a STOP cell, so the line is high there
    have hadd : cellOf a b u v (D - L + L) ≤ cellOf a b u v (D - L) + c.nStop :=
      cell_add hbL hav hlo hLs
    rw [show D - L + L = D by omega] at hadd
    have hpm := cell_mono (a := a) (b := b) (u := u) (v := v) (show D - L ≤ D - 1 by omega)
    have hhiP : getBit4 (inp (W + (D - L - W))).inPin c.pin = 1#1 := by
      rw [show W + (D - L - W) = D - L by omega, hline _ (by omega)]
      exact frameBit_stop data (by omega)
    -- w: the first high cycle at or after W
    obtain ⟨j, hj, hwhi, hwlo⟩ := exists_first (fun d => getBit4 (inp d).inPin c.pin = 1#1) W
      (D - L - W) hhiP
    -- from w on the line stays high until D
    have hHigh : ∀ d, W + j ≤ d → d < D → getBit4 (inp d).inPin c.pin = 1#1 := by
      intro d hwd hdD
      have h1 := cell_mono (a := a) (b := b) (u := u) (v := v) hwd
      have h2 := cell_mono (a := a) (b := b) (u := u) (v := v) (show W ≤ W + j by omega)
      have h3 := cell_mono (a := a) (b := b) (u := u) (v := v) (show d ≤ D - 1 by omega)
      rw [hline d hdD]
      by_cases heq : cellOf a b u v d = cellOf a b u v (W + j)
      · rw [heq, ← hline (W + j) (by omega)]; exact hwhi
      · exact frameBit_stop data (by omega)
    -- the lane waits at the WAITPIN_HI until w
    have hstall : ∀ i, i ≤ j → Approx 0#8 e0 (runF rom inp s (W + i)) := by
      intro i
      induction i with
      | zero => intro _; exact hA0 W e0 he0
      | succ i ih =>
        intro hi
        rw [show W + (i + 1) = (W + i) + 1 by omega, runF_succ']
        have hlow : getBit4 (inp (W + i)).inPin c.pin ≠ 1#1 := hwlo i (by omega)
        apply approx_wait_stall (ih (by omega)) he0d (isWaitOn_op he0w)
        rw [waitMet_high he0w]
        simpa using hlow
    -- second segment: from the release at w back to the head
    have hA1 := seg_sound (byte := 0#8) c.fuel true e0 tr1 (runF rom inp s (W + j))
      (fun k => inp (k + (W + j))) htr1 (hstall j (Nat.le_refl _))
      (fun _ => by
        rw [(hstall j (Nat.le_refl _)).pc]
        apply firstOk_wait (isWaitOn_op he0w)
        rw [waitMet_high he0w]
        simpa using hwhi)
      L e1 he1
    rw [← runF_add] at hA1
    -- ready at w + L
    have hready : RxReady c.pin c.head (runF rom inp s (W + j + L)) := by
      refine ⟨hA1.pc.trans he1pc, hA1.delay.trans he1d, ?_⟩
      rw [show W + j + L = (W + j + L - 1) + 1 by omega, runF_prevInPin]
      exact hHigh _ (by omega) (by omega)
    -- idle at the head until D
    have hidle : ∀ n, W + j + L + n ≤ D → RxReady c.pin c.head (runF rom inp s (W + j + L + n)) := by
      intro n
      induction n with
      | zero => intro _; exact hready
      | succ n ih =>
        intro hn
        obtain ⟨hpc, hd, hpv⟩ := ih (by omega)
        rw [show W + j + L + (n + 1) = (W + j + L + n) + 1 by omega, runF_succ']
        have hop : BitVec.extractLsb' 12 4 (rom (runF rom inp s (W + j + L + n)).pc) = Op.WAITPIN := by
          rw [hpc]; exact isWaitOn_op hhead
        have hcur := hHigh (W + j + L + n) (by omega) (by omega)
        rw [stepIn_wait_stall rom _ _ hd hop (by rw [hpc, waitMet_fall hhead, hpv, hcur]; rfl)]
        exact ⟨hpc, hd, hcur⟩
    have := hidle (D - (W + j + L)) (by omega)
    rwa [show W + j + L + (D - (W + j + L)) = D by omega] at this

/-- **Idle at the head.** While the line stays high, a receiver whose head is `WAITPIN_FALL` on
    the line pin stays at its head, armed. With `checkRx_sound` this chains frames separated by
    any idle gap (the next frame's phase is again arbitrary). -/
theorem rx_idle_step {rom : BitVec 6 → BitVec 16} {pin : BitVec 2} {head : BitVec 6}
    (hhead : isWaitOn 3#2 pin (rom head) = true) {s : LaneState} {i : LaneIn}
    (hs : RxReady pin head s) (hhi : getBit4 i.inPin pin = 1#1) :
    RxReady pin head (stepIn rom s i) := by
  obtain ⟨hpc, hd, hpv⟩ := hs
  have hop : BitVec.extractLsb' 12 4 (rom s.pc) = Op.WAITPIN := by rw [hpc]; exact isWaitOn_op hhead
  rw [stepIn_wait_stall rom s i hd hop (by rw [hpc, waitMet_fall hhead, hpv, hhi]; rfl)]
  exact ⟨hpc, hd, hhi⟩

/-- The sample cycles the checker computed (empty if the program is not analysable). -/
def rxSamples (rom : BitVec 6 → BitVec 16) (c : RxContract) : List Nat :=
  ((analyzeRx rom c).map (·.samples)).getD []

/-- **Receiver checker soundness**, stated on `checkRx`. For every program `rom` and contract
    `c` with `checkRx rom c = true`, every bit period `a/b ∈ [pLo, pHi]`, every phase
    `u/v ∈ [0, 1)`, every data sequence, every lane state at the loop head, and every input whose
    line pin carries the frame up to cycle `D` (the first cycle of the next frame's START cell):
    sample `k` is an `INBIT` on the line pin that reads data bit `k`, and the lane is back at its
    loop head, armed, on cycle `D`. -/
theorem checkRx_sound {rom : BitVec 6 → BitVec 16} {c : RxContract} (h : checkRx rom c = true)
    {a b u v : Nat} (hb : 0 < b) (huv : u < v)
    (hlo : c.pLo.num * b ≤ a * c.pLo.den) (hhi : a * c.pHi.den ≤ c.pHi.num * b)
    (data : Nat → BitVec 1) (inp : Nat → LaneIn) (s : LaneState)
    (hs : RxReady c.pin c.head s) (D : Nat)
    (hD1 : cellOf a b u v (D - 1) < c.frameLen) (hD2 : c.frameLen ≤ cellOf a b u v D)
    (hline : ∀ d, d < D →
      getBit4 (inp d).inPin c.pin = frameBit c.nData data (cellOf a b u v d)) :
    (rxSamples rom c).length = c.nData ∧
    (∀ k τ, (rxSamples rom c)[k]? = some τ →
      (runF rom inp s τ).delay = 0#8 ∧ isInbitOn c.pin (rom (runF rom inp s τ).pc) = true ∧
      (runF rom inp s (τ + 1)).carry = data k) ∧
    RxReady c.pin c.head (runF rom inp s D) := by
  unfold checkRx at h
  split at h
  · rename_i t ht
    have hc : RxOk c t := of_decide_eq_true h
    have := analyzeRx_sound ht hc hb huv hlo hhi data inp s hs D hD1 hD2 hline
    simp only [rxSamples, ht, Option.map_some, Option.getD_some]
    exact ⟨hc.2.2.2.2.2.2.1, this.1, this.2.2⟩
  · simp at h

end Plumb.Timing
