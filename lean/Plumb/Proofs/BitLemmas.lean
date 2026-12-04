/-!
# Kernel-checked bit-vector helpers (`Plumb.Proofs.BitLemmas`)

Small lemmas and tactics that replace `bv_decide` in Plumb's proofs. `bv_decide` trusts
Lean's compiled LRAT checker (`Lean.ofReduceBool`); everything here is checked by the kernel and
depends only on `propext`, `Classical.choice` and `Quot.sound`.

* `bv_bits` proves an equation between bit-vectors built from `++`, `extractLsb'`, `>>>` by a
  constant and literals: it unrolls `BitVec.eq_of_getLsbD_eq` into one goal per bit index (the
  width is a literal), and `simp` evaluates every index condition on numerals.
* `bv_bits_all` does the same for `∧`/`∨` combinations and uses the hypotheses; `bv_bits_goal`
  is goal-only and also unfolds `let`-bound locals.
* `bv4_cases` enumerates the 16 values of a `BitVec 4` (`bv_omega`, i.e. `omega` on `toNat`).
-/

namespace Plumb.Proofs.BitLemmas

theorem forall_lt_succ {P : Nat → Prop} {n : Nat} :
    (∀ i, i < n + 1 → P i) ↔ (∀ i, i < n → P i) ∧ P n := by
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  · intro ⟨h1, h2⟩ i hi
    by_cases h : i < n
    · exact h1 i h
    · have : i = n := by omega
      subst this; exact h2

theorem forall_lt_zero {P : Nat → Prop} : (∀ i, i < 0 → P i) ↔ True := by
  simp

/-- Every 4-bit value is one of the sixteen literals. -/
theorem bv4_cases (x : BitVec 4) :
    x = 0x0#4 ∨ x = 0x1#4 ∨ x = 0x2#4 ∨ x = 0x3#4 ∨
    x = 0x4#4 ∨ x = 0x5#4 ∨ x = 0x6#4 ∨ x = 0x7#4 ∨
    x = 0x8#4 ∨ x = 0x9#4 ∨ x = 0xA#4 ∨ x = 0xB#4 ∨
    x = 0xC#4 ∨ x = 0xD#4 ∨ x = 0xE#4 ∨ x = 0xF#4 := by
  bv_omega

theorem eq_iff_bits {w : Nat} {x y : BitVec w} :
    x = y ↔ ∀ i, i < w → x.getLsbD i = y.getLsbD i :=
  ⟨fun h _ _ => h ▸ rfl, BitVec.eq_of_getLsbD_eq⟩

theorem toNat_zero_append {w : Nat} (a : BitVec w) : (0#1 ++ a).toNat = a.toNat := by
  rw [BitVec.toNat_append]; simp

end Plumb.Proofs.BitLemmas

/-- Prove a bit-vector equation by checking every bit index separately (the width must be a
    literal). Kernel-checked; no `bv_decide`. Extra simp lemmas can be passed: `bv_bits [foo]`. -/
syntax "plumb_bv_bits" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| plumb_bv_bits) => `(tactic| plumb_bv_bits [])
  | `(tactic| plumb_bv_bits [$ls,*]) => `(tactic| (
      apply BitVec.eq_of_getLsbD_eq
      simp -index only [Plumb.Proofs.BitLemmas.forall_lt_succ, Plumb.Proofs.BitLemmas.forall_lt_zero,
        BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
        BitVec.extractLsb'_toNat, $ls,*]
      simp))

/-- One pass of `bv_bits_all`: turn every bit-vector equation in the goal and the hypotheses into
    one equation per bit, and push `getLsbD` through `++`, `extractLsb'`, `>>>` and bitwise ops. -/
syntax "bv_bits_split" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| bv_bits_split) => `(tactic| bv_bits_split [])
  | `(tactic| bv_bits_split [$ls,*]) => `(tactic| (
      try simp only [beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at *
      try simp only [Plumb.Proofs.BitLemmas.eq_iff_bits, Plumb.Proofs.BitLemmas.forall_lt_succ,
        Plumb.Proofs.BitLemmas.forall_lt_zero] at *
      -- `-index`: after `simp` has normalized `BitVec (1+1)` to `BitVec 2` in a term's type but
      -- not in its `HAppend` instance, the indexed lookup of `getLsbD_append` misses.
      try simp -index only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
        BitVec.getLsbD_not, BitVec.getElem_append, BitVec.getElem_extractLsb', BitVec.getElem_and,
        BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_ushiftRight,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, ↓reduceDIte, $ls,*] at *))

/-- Like `bv_bits`, for any propositional combination of bit-vector equations (`∧`, `∨`, `¬`),
    using the bit-vector equations in the local context: every equation, in the goal and in the
    hypotheses, is split into one equation per bit, then `simp_all` closes the Boolean goal. If
    `simp_all` only exposes more bit-vector structure (say by reducing a `match`), split again. -/
syntax "plumb_bv_bits_all" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| plumb_bv_bits_all) => `(tactic| plumb_bv_bits_all [])
  | `(tactic| plumb_bv_bits_all [$ls,*]) => `(tactic| (
      bv_bits_split [$ls,*]
      first
        | (simp_all; done)
        | (try simp_all
           bv_bits_split [$ls,*]
           simp_all)))

/-- Goal-only variant of `bv_bits_all` that also unfolds `let`-bound locals (`zetaDelta`), for
    goals stated about `let` names introduced earlier in a tactic proof. -/
syntax "bv_bits_goal" : tactic
macro_rules
  | `(tactic| bv_bits_goal) => `(tactic| (
      simp only [beq_iff_eq, beq_eq_false_iff_ne, ne_eq,
        Plumb.Proofs.BitLemmas.eq_iff_bits, Plumb.Proofs.BitLemmas.forall_lt_succ,
        Plumb.Proofs.BitLemmas.forall_lt_zero]
      simp -index +zetaDelta only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
        BitVec.getLsbD_not, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
      simp +zetaDelta
      done))
