import Std.Tactic.BVDecide
import Plumb.Spec.Crossbar
import Plumb.RTL.Crossbar

/-!
# Machine-Checked Proofs for Pin Crossbar & Inter-Lane Event Crossbar (`Plumb.Proofs.CrossbarProofs`)

Zero `sorry`s, pure Lean kernel axioms only. Proves:
1. Bit-exact equivalence between Sparkle `route16Sig` / `eventXbarSig` and `Plumb.Spec.Crossbar`.
2. Reset identity routing (`route16 src identitySel64 = src`).
3. Crossbar channel isolation (non-interference between unselected pins).
4. Reprogramming readback (`setSel64` sets the exact 4-bit channel cleanly).
-/

namespace Plumb.Proofs

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Plumb.Spec
open Plumb.RTL

private theorem mux16_bv_eq (bits : BitVec 16) (sel : BitVec 4) :
    (if sel == 0x0#4 then BitVec.extractLsb' 0 1 bits
     else if sel == 0x1#4 then BitVec.extractLsb' 1 1 bits
     else if sel == 0x2#4 then BitVec.extractLsb' 2 1 bits
     else if sel == 0x3#4 then BitVec.extractLsb' 3 1 bits
     else if sel == 0x4#4 then BitVec.extractLsb' 4 1 bits
     else if sel == 0x5#4 then BitVec.extractLsb' 5 1 bits
     else if sel == 0x6#4 then BitVec.extractLsb' 6 1 bits
     else if sel == 0x7#4 then BitVec.extractLsb' 7 1 bits
     else if sel == 0x8#4 then BitVec.extractLsb' 8 1 bits
     else if sel == 0x9#4 then BitVec.extractLsb' 9 1 bits
     else if sel == 0xA#4 then BitVec.extractLsb' 10 1 bits
     else if sel == 0xB#4 then BitVec.extractLsb' 11 1 bits
     else if sel == 0xC#4 then BitVec.extractLsb' 12 1 bits
     else if sel == 0xD#4 then BitVec.extractLsb' 13 1 bits
     else if sel == 0xE#4 then BitVec.extractLsb' 14 1 bits
     else BitVec.extractLsb' 15 1 bits) = mux16 bits sel := by
  unfold mux16
  bv_decide

/-- Sparkle `mux16Sig` matches `Plumb.Spec.mux16` for ALL 16-bit vectors, selectors, and cycles `t`. -/
theorem mux16Sig_eq_spec {dom : DomainConfig}
    (bits : Signal dom (BitVec 16))
    (sel  : Signal dom (BitVec 4)) (t : Nat) :
    (mux16Sig bits sel).atTime t = mux16 (bits.atTime t) (sel.atTime t) := by
  exact mux16_bv_eq (bits.val t) (sel.val t)

/-- Sparkle `route16Sig` matches `Plumb.Spec.route16` for ALL inputs, routing configs, and cycles `t`. -/
theorem route16Sig_eq_spec {dom : DomainConfig}
    (src   : Signal dom (BitVec 16))
    (sel64 : Signal dom (BitVec 64)) (t : Nat) :
    (route16Sig src sel64).atTime t = route16 (src.atTime t) (sel64.atTime t) := by
  unfold route16Sig
  change
    ((mux16Sig src (sel64.map (BitVec.extractLsb' 60 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 56 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 52 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 48 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 44 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 40 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 36 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 32 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 28 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 24 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 20 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 16 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 12 4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 8  4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 4  4 ·))).atTime t ++
     (mux16Sig src (sel64.map (BitVec.extractLsb' 0  4 ·))).atTime t) =
    route16 (src.atTime t) (sel64.atTime t)
  simp only [mux16Sig_eq_spec]
  rfl

/-- Default reset crossbar (`identitySel64`) is the exact identity permutation on all 16 pins. -/
theorem route16_identity (src : BitVec 16) :
    route16 src identitySel64 = src := by
  unfold route16 identitySel64 mux16
  bv_decide

/-- Crossbar channel isolation: mutating any source bit other than `sel` leaves `mux16` unchanged. -/
theorem mux16_isolation (bits1 bits2 : BitVec 16) (sel : BitVec 4)
    (h : BitVec.extractLsb' 0 1 (bits1 >>> sel.toNat) = BitVec.extractLsb' 0 1 (bits2 >>> sel.toNat)) :
    mux16 bits1 sel = mux16 bits2 sel := by
  exact h

/-- Reprogramming one channel `idx` via `setSel64` sets that channel's 4-bit selector cleanly. -/
theorem setSel64_readback (sel64 : BitVec 64) (idx val : BitVec 4) :
    BitVec.extractLsb' 0 4 ((setSel64 sel64 idx val) >>> (idx.toNat * 4)) = val := by
  unfold setSel64
  have h : idx = 0x0#4 ∨ idx = 0x1#4 ∨ idx = 0x2#4 ∨ idx = 0x3#4 ∨
           idx = 0x4#4 ∨ idx = 0x5#4 ∨ idx = 0x6#4 ∨ idx = 0x7#4 ∨
           idx = 0x8#4 ∨ idx = 0x9#4 ∨ idx = 0xA#4 ∨ idx = 0xB#4 ∨
           idx = 0xC#4 ∨ idx = 0xD#4 ∨ idx = 0xE#4 ∨ idx = 0xF#4 := by bv_decide
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> bv_decide

/-- Sparkle `eventXbarSig` matches `Plumb.Spec.eventXbar` at every cycle `t`. -/
theorem eventXbarSig_eq_spec {dom : DomainConfig}
    (e0 e1 e2 e3 : Signal dom (BitVec 4)) (t : Nat) :
    (eventXbarSig e0 e1 e2 e3).atTime t =
      eventXbar (e0.atTime t) (e1.atTime t) (e2.atTime t) (e3.atTime t) := by
  rfl

/-- Any lane asserting an event mask guarantees that mask appears on the global event bus. -/
theorem eventXbar_preserves_pulse (e0 e1 e2 e3 mask : BitVec 4)
    (h : (e0 &&& mask) = mask) :
    (eventXbar e0 e1 e2 e3 &&& mask) = mask := by
  unfold eventXbar
  bv_decide

end Plumb.Proofs
