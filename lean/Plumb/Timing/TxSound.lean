import Plumb.Timing.Check

/-!
# Soundness of the transmitter checker (`Plumb.Timing.TxSound`)

`checkTx_sound`: for **every** program `rom` and contract `c` with `checkTx rom c = true`, from
any lane state at the loop head (line idle high and driven) with byte `byte` at the head of the
host FIFO, the pin equals `txWave c byte t0 τ` on every cycle `τ ≤ T` (START edge at `t0`, each
later edge exactly `bitLen` cycles after the previous one), stays driven, and the lane is back at
its loop head on cycle `T ≥ t0 + frameLen · bitLen`, where `(t0, T) = analyzeTx rom c`. Every
other input is arbitrary.
-/

namespace Plumb.Timing

open Plumb.Spec Plumb.Firmware

/-- The transmitter's loop head: line high and driven. -/
def TxReady (c : TxContract) (s : LaneState) : Prop :=
  s.pc = c.head ∧ s.delay = 0#8 ∧ getBit4 s.outPin c.pin = 1#1 ∧ getBit4 s.outOe c.pin = 1#1

theorem txTraceOk_get {c : TxContract} {t0 : Nat} :
    ∀ (k0 : Nat) (tr : List AState) (j : Nat) (a : AState), txTraceOk c t0 k0 tr = true →
      tr[j]? = some a → a.out c.pin = txWaveA c t0 (k0 + j) ∧ a.oe c.pin = .const 1#1
  | _, [], _, _, _, h => by simp at h
  | k0, x :: xs, j, a, h, ha => by
    simp only [txTraceOk, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simp at ha; subst ha; simpa using h.1
    | succ j =>
      simp only [List.getElem?_cons_succ] at ha
      have := txTraceOk_get (k0 + 1) xs j a h.2 ha
      rwa [show k0 + 1 + j = k0 + (j + 1) by omega] at this

theorem txWaveA_sound {c : TxContract} {byte : BitVec 8} {t0 τ : Nat} {x : BitVec 1}
    (h : (txWaveA c t0 τ).Approx byte x) : x = txWave c byte t0 τ := by
  unfold txWaveA at h
  unfold txWave
  by_cases h1 : τ < t0
  · simp only [h1, if_true, ABit.Approx] at h ⊢; exact h
  · simp only [h1, if_false] at h ⊢
    by_cases h2 : (τ - t0) / c.bitLen = 0
    · simp only [h2, if_true, ABit.Approx] at h ⊢; exact h
    · simp only [h2, if_false] at h ⊢
      by_cases h3 : (τ - t0) / c.bitLen ≤ c.nData
      · simp only [h3, if_true, ABit.Approx] at h ⊢; exact h
      · simp only [h3, if_false, ABit.Approx] at h ⊢; exact h

theorem analyzeTx_spec {rom : BitVec 6 → BitVec 16} {c : TxContract} {t0 T : Nat}
    (h : analyzeTx rom c = some (t0, T)) :
    BitVec.extractLsb' 12 4 (rom c.head) = Op.HOST_IO ∧
    BitVec.extractLsb' 8 2 (rom c.head) = 1#2 ∧
    ∃ tr e, seg rom c.head c.fuel true (txStart c) = some tr ∧ tr.length = T + 1 ∧
      tr[T]? = some e ∧ e.delay = 0#8 ∧ e.pc = c.head := by
  unfold analyzeTx at h
  split at h
  · rename_i hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    refine ⟨hh.1, hh.2, ?_⟩
    split at h
    · simp at h
    rename_i tr htr
    split at h
    · rename_i e t0' he _
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have hl : tr.length = (tr.length - 1) + 1 := by
          have := (List.getElem?_eq_some_iff.mp he).1; omega
        exact ⟨tr, e, htr, hl, he, hc.1, hc.2⟩
      · simp at h
    · simp at h
  · simp at h

/-- **Transmitter soundness** (see the module doc). -/
theorem checkTx_sound {rom : BitVec 6 → BitVec 16} {c : TxContract} (h : checkTx rom c = true)
    (byte : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : TxReady c s)
    (hvld : (inp 0).hostRxVld = 1#1) (hrx : (inp 0).hostRx = byte) :
    ∃ t0 T, analyzeTx rom c = some (t0, T) ∧ t0 + c.frameLen * c.bitLen ≤ T ∧
      (∀ τ, τ ≤ T →
        getBit4 (runF rom inp s τ).outPin c.pin = txWave c byte t0 τ ∧
        getBit4 (runF rom inp s τ).outOe c.pin = 1#1) ∧
      TxReady c (runF rom inp s T) := by
  unfold checkTx at h
  split at h
  · rename_i t0 T ht
    split at h
    · rename_i tr htr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hP, hTF⟩, hok⟩ := h
      obtain ⟨hop, hrs, tr', e, htr', hl, he, hed, hepc⟩ := analyzeTx_spec ht
      rw [htr] at htr'
      simp only [Option.some.injEq] at htr'
      subst htr'
      obtain ⟨hpc, hd, hout, hoe⟩ := hs
      have hA0 : Approx byte (txStart c) s := by
        refine ⟨hpc, hd, fun _ => trivial, trivial, fun i => ?_, fun i => ?_⟩
        · simp only [txStart, upd]
          split
          · next hi => simp only [beq_iff_eq] at hi; subst hi; exact hout
          · trivial
        · simp only [txStart, upd]
          split
          · next hi => simp only [beq_iff_eq] at hi; subst hi; exact hoe
          · trivial
      have hA := seg_sound (byte := byte) c.fuel true (txStart c) tr s inp htr hA0
        (fun _ => by
          rw [hpc]
          refine ⟨fun h => by rw [hop] at h; exact absurd h (by decide), fun _ _ => ⟨hvld, hrx⟩⟩)
      have hwave : ∀ τ, τ ≤ T →
          getBit4 (runF rom inp s τ).outPin c.pin = txWave c byte t0 τ ∧
          getBit4 (runF rom inp s τ).outOe c.pin = 1#1 := by
        intro τ hτ
        have hx := List.getElem?_eq_getElem (show τ < tr.length by omega)
        have hAτ := hA τ _ hx
        obtain ⟨ho, he'⟩ := txTraceOk_get 0 tr τ _ hok hx
        rw [Nat.zero_add] at ho
        have h1 := hAτ.out c.pin
        have h2 := hAτ.oe c.pin
        rw [ho] at h1
        rw [he'] at h2
        exact ⟨txWaveA_sound h1, h2⟩
      refine ⟨t0, T, ht, hTF, hwave, ?_⟩
      have hAT := hA T e he
      obtain ⟨hwT, hoT⟩ := hwave T (Nat.le_refl _)
      have hF : 1 ≤ c.frameLen := by unfold TxContract.frameLen; omega
      have hge : c.frameLen ≤ (T - t0) / c.bitLen := by
        rw [Nat.le_div_iff_mul_le hP]
        omega
      have hFP : c.bitLen ≤ c.frameLen * c.bitLen := Nat.le_mul_of_pos_left _ hF
      refine ⟨hAT.pc.trans hepc, hAT.delay.trans hed, ?_, hoT⟩
      rw [hwT]
      unfold txWave
      have hn : c.nData < c.frameLen := by unfold TxContract.frameLen; omega
      simp only [show ¬ T < t0 by omega, if_false, show (T - t0) / c.bitLen ≠ 0 by omega,
        show ¬ (T - t0) / c.bitLen ≤ c.nData by omega]
    · simp at h
  · simp at h

end Plumb.Timing
