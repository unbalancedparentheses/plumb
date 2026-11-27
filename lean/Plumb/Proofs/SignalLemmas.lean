import Sparkle

/-!
# Fast Simplification Lemmas for Sparkle `Signal` Proofs (`Plumb.Proofs.SignalLemmas`)

Eliminates all kernel unfolding overhead when proving bit-exact equivalence
between Sparkle Signal-DSL circuits and pure `BitVec` specifications.
-/

namespace Plumb.Proofs

open Sparkle.Core.Domain
open Sparkle.Core.Signal

@[simp] theorem atTime_lit {dom : DomainConfig} {α : Type} (x : α) (t : Nat) :
    (Signal.lit dom x).atTime t = x := rfl

@[simp] theorem atTime_pure {dom : DomainConfig} {α : Type} (x : α) (t : Nat) :
    (Signal.pure (dom := dom) x).atTime t = x := rfl

@[simp] theorem atTime_map {dom : DomainConfig} {α β : Type}
    (f : α → β) (s : Signal dom α) (t : Nat) :
    (s.map f).atTime t = f (s.atTime t) := rfl

@[simp] theorem atTime_mux {dom : DomainConfig} {α : Type}
    (c : Signal dom Bool) (a b : Signal dom α) (t : Nat) :
    (Signal.mux c a b).atTime t = if c.atTime t then a.atTime t else b.atTime t := rfl

@[simp] theorem atTime_beq {dom : DomainConfig} {α : Type} [BEq α]
    (a b : Signal dom α) (t : Nat) :
    (a === b).atTime t = (a.atTime t == b.atTime t) := rfl

@[simp] theorem atTime_append {dom : DomainConfig} {m n : Nat}
    (a : Signal dom (BitVec m)) (b : Signal dom (BitVec n)) (t : Nat) :
    (a ++ b).atTime t = (a.atTime t ++ b.atTime t) := rfl

@[simp] theorem atTime_add {dom : DomainConfig} {n : Nat}
    (a b : Signal dom (BitVec n)) (t : Nat) :
    (a + b).atTime t = a.atTime t + b.atTime t := rfl

@[simp] theorem atTime_sub {dom : DomainConfig} {n : Nat}
    (a b : Signal dom (BitVec n)) (t : Nat) :
    (a - b).atTime t = a.atTime t - b.atTime t := rfl

@[simp] theorem atTime_and {dom : DomainConfig} {n : Nat}
    (a b : Signal dom (BitVec n)) (t : Nat) :
    (a &&& b).atTime t = (a.atTime t &&& b.atTime t) := rfl

@[simp] theorem atTime_or {dom : DomainConfig} {n : Nat}
    (a b : Signal dom (BitVec n)) (t : Nat) :
    (a ||| b).atTime t = (a.atTime t ||| b.atTime t) := rfl

@[simp] theorem atTime_xor {dom : DomainConfig} {n : Nat}
    (a b : Signal dom (BitVec n)) (t : Nat) :
    (a ^^^ b).atTime t = (a.atTime t ^^^ b.atTime t) := rfl

@[simp] theorem atTime_complement {dom : DomainConfig} {n : Nat}
    (a : Signal dom (BitVec n)) (t : Nat) :
    (~~~a).atTime t = ~~~(a.atTime t) := rfl

@[simp] theorem atTime_register_zero {dom : DomainConfig} {α : Type}
    (init : α) (s : Signal dom α) :
    (Signal.register init s).atTime 0 = init := rfl

@[simp] theorem atTime_register_succ {dom : DomainConfig} {α : Type}
    (init : α) (s : Signal dom α) (t : Nat) :
    (Signal.register init s).atTime (t + 1) = s.atTime t := rfl

end Plumb.Proofs
