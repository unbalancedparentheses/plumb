/-!
# Bit-cell arithmetic (`Plumb.Timing.Arith`)

A transmitter with bit period `P = a / b` cycles whose frame started `φ = u / v` cycles
(`0 ≤ φ < 1`) before the receiver's cycle 0 puts receiver cycle `d` in bit cell
`⌊(d + φ) / P⌋ = cellOf a b u v d`. The checker's conditions are linear inequalities in the
range bounds `pLo = aL / bL ≤ P ≤ pHi = aH / bH`; these lemmas turn them into facts about
`cellOf` for every `P` in range and every phase.
-/

namespace Plumb.Timing

/-- Bit cell of receiver cycle `d`: `⌊(d + u/v) / (a/b)⌋`. -/
def cellOf (a b u v d : Nat) : Nat := b * (d * v + u) / (a * v)

theorem cell_mono {a b u v d d' : Nat} (h : d ≤ d') : cellOf a b u v d ≤ cellOf a b u v d' :=
  Nat.div_le_div_right (Nat.mul_le_mul_left b (Nat.add_le_add_right (Nat.mul_le_mul_right v h) u))

/-- If `k · pHi ≤ d` then cycle `d` is in cell `k` or later, for every `P ≤ pHi` and phase. -/
theorem cell_ge {a b u v d k aH bH : Nat} (hbH : 0 < bH) (hav : 0 < a * v)
    (hhi : a * bH ≤ aH * b) (hk : k * aH ≤ d * bH) : k ≤ cellOf a b u v d := by
  unfold cellOf
  rw [Nat.le_div_iff_mul_le hav]
  have h1 : (k * a) * bH ≤ (d * b) * bH := by
    calc (k * a) * bH = k * (a * bH) := by ac_rfl
      _ ≤ k * (aH * b) := Nat.mul_le_mul_left k hhi
      _ = (k * aH) * b := by ac_rfl
      _ ≤ (d * bH) * b := Nat.mul_le_mul_right b hk
      _ = (d * b) * bH := by ac_rfl
  have h2 : k * a ≤ d * b := Nat.le_of_mul_le_mul_right h1 hbH
  calc k * (a * v) = (k * a) * v := by ac_rfl
    _ ≤ (d * b) * v := Nat.mul_le_mul_right v h2
    _ = b * (d * v) := by ac_rfl
    _ ≤ b * (d * v + u) := Nat.mul_le_mul_left b (Nat.le_add_right _ _)

/-- If `d + 1 ≤ (k + 1) · pLo` then cycle `d` is in cell `k` or earlier, for every `P ≥ pLo` and
    every phase `< 1`. -/
theorem cell_lt {a b u v d k aL bL : Nat} (hbL : 0 < bL) (hb : 0 < b) (huv : u < v)
    (hav : 0 < a * v) (hlo : aL * b ≤ a * bL) (hk : (d + 1) * bL ≤ (k + 1) * aL) :
    cellOf a b u v d < k + 1 := by
  unfold cellOf
  rw [Nat.div_lt_iff_lt_mul hav]
  have h1 : ((d + 1) * b) * bL ≤ ((k + 1) * a) * bL := by
    calc ((d + 1) * b) * bL = ((d + 1) * bL) * b := by ac_rfl
      _ ≤ ((k + 1) * aL) * b := Nat.mul_le_mul_right b hk
      _ = (k + 1) * (aL * b) := by ac_rfl
      _ ≤ (k + 1) * (a * bL) := Nat.mul_le_mul_left (k + 1) hlo
      _ = ((k + 1) * a) * bL := by ac_rfl
  have h2 : (d + 1) * b ≤ (k + 1) * a := Nat.le_of_mul_le_mul_right h1 hbL
  calc b * (d * v + u) < b * (d * v + v) := Nat.mul_lt_mul_of_pos_left (by omega) hb
    _ = ((d + 1) * b) * v := by simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; ac_rfl
    _ ≤ ((k + 1) * a) * v := Nat.mul_le_mul_right v h2
    _ = (k + 1) * (a * v) := by ac_rfl

/-- If `L ≤ s · pLo` then `L` cycles advance at most `s` cells. -/
theorem cell_add {a b u v d L s aL bL : Nat} (hbL : 0 < bL) (hav : 0 < a * v)
    (hlo : aL * b ≤ a * bL) (hL : L * bL ≤ s * aL) :
    cellOf a b u v (d + L) ≤ cellOf a b u v d + s := by
  unfold cellOf
  have h1 : (L * b) * bL ≤ (s * a) * bL := by
    calc (L * b) * bL = (L * bL) * b := by ac_rfl
      _ ≤ (s * aL) * b := Nat.mul_le_mul_right b hL
      _ = s * (aL * b) := by ac_rfl
      _ ≤ s * (a * bL) := Nat.mul_le_mul_left s hlo
      _ = (s * a) * bL := by ac_rfl
  have h2 : L * b ≤ s * a := Nat.le_of_mul_le_mul_right h1 hbL
  have h3 : b * ((d + L) * v + u) ≤ b * (d * v + u) + s * (a * v) := by
    calc b * ((d + L) * v + u) = b * (d * v + u) + (L * b) * v := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]; ac_rfl
      _ ≤ b * (d * v + u) + (s * a) * v := Nat.add_le_add_left (Nat.mul_le_mul_right v h2) _
      _ = b * (d * v + u) + s * (a * v) := by ac_rfl
  calc b * ((d + L) * v + u) / (a * v) ≤ (b * (d * v + u) + s * (a * v)) / (a * v) :=
        Nat.div_le_div_right h3
    _ = b * (d * v + u) / (a * v) + s := Nat.add_mul_div_right _ _ hav

/-- With `P ≥ 1`, cycle 0 is in cell 0. -/
theorem cell_zero {a b u v : Nat} (ha : 0 < a) (hba : b ≤ a) (huv : u < v) :
    cellOf a b u v 0 = 0 := by
  unfold cellOf
  apply Nat.div_eq_of_lt
  calc b * (0 * v + u) = b * u := by simp
    _ ≤ a * u := Nat.mul_le_mul_right u hba
    _ < a * v := Nat.mul_lt_mul_of_pos_left huv ha

/-- Bounds on `P = a/b` from `pLo ≤ P` with `pLo ≥ 1`: `a > 0` and `b ≤ a`. -/
theorem period_ge_one {a b aL bL : Nat} (hbL : 0 < bL) (hb : 0 < b) (hLL : bL ≤ aL)
    (hlo : aL * b ≤ a * bL) : 0 < a ∧ b ≤ a := by
  have h1 : b * bL ≤ a * bL := by
    calc b * bL = bL * b := Nat.mul_comm _ _
      _ ≤ aL * b := Nat.mul_le_mul_right b hLL
      _ ≤ a * bL := hlo
  have h2 : b ≤ a := Nat.le_of_mul_le_mul_right h1 hbL
  exact ⟨by omega, h2⟩

end Plumb.Timing
