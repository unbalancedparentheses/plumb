import Plumb.Proofs.RtlFirmware
import Plumb.Proofs.EthTxPins

/-!
# The 10BASE-T serializer on the chip and the RTL (`Plumb.Proofs.RtlEthTx`)

Lifts the serializer's behaviour (`Plumb.Proofs.EthTxTiming`) to the chip model with the
serializer (`stepChipEth`) and, through the whole-chip refinement `chip_refines`, to the
`PlumbCore` RTL, with the serializer **enabled**. Kernel-checked: no `bv_decide`.

* **Who owns a pin** (`pin_eth`, `rtl_pin_eth`). On every run-mode cycle each physical output
  pin either shows what the chip without the serializer shows (`pinsOut`, from the lanes), or,
  when the serializer *owns* its logical source (`ethOwns`: active, the source is output 0 or 1
  of the serializer's TX lane), the serializer's TX+ / TX- with its output enable set. Nothing
  else changes: the lanes, FIFOs, codec and crossbars evolve exactly as in `stepChip`
  (`chipRunEth_chip`), because the serializer only reads the lanes' registered `HOST_TX`.
* **Free pins** (`rtl_pin_free`). A pin whose logical source the serializer can never own
  (`ethFree`: disabled, another lane, or output 2 or 3) behaves exactly as without the serializer,
  for the whole run-mode stretch: the serializer's configuration cannot change in run mode.
* **10 Mbit/s on the pins** (`rtl_eth_bit_cell`, `rtl_eth_bit_10M`). From the start of any bit of
  the preamble, data or FCS, every RTL output pin routed from TX+ carries `~b` for `h1` cycles and
  then `b` for `h2` cycles (TX- the complement, `uio_oe` set), whatever the inputs; with the
  shipped `h1 = 3, h2 = 2` each bit is 5 cycles, 100 ns at 50 MHz.
-/

namespace Plumb.Proofs.RtlEth

open LambdaHDL Plumb.Spec Plumb.RTL Plumb.Firmware Plumb.Proofs Plumb.Proofs.Chip
open Plumb.Proofs.RtlFirmware Plumb.Proofs.LaneIsolation Plumb.Proofs.EthTx

/-! ## On the RTL -/

theorem run_rel_eth_N (ins : Nat → BitVec 8 × BitVec 8) (S : ChipStateEth) (m : ModState)
    (hR : RelEth S m) (n : Nat) : RelEth (chipRunEth ins S n) (rtlRunN ins m n) := by
  induction n generalizing ins S m with
  | zero => exact hR
  | succ n ih => exact ih _ _ _ (chip_step_rel_eth hR (ins 0).1 (ins 0).2)

/-- The chip with its serializer after the prefix `pre` from reset. -/
noncomputable abbrev specAfterEth (pre : List (BitVec 8 × BitVec 8)) : ChipStateEth := specRunEth {} pre
/-- The `PlumbCore` RTL after the same prefix from reset. -/
noncomputable abbrev rtlAfterEth (pre : List (BitVec 8 × BitVec 8)) : ModState :=
  rtlRun (initDesignState plumbDesign) pre

theorem chipRunEth_after (pre : List (BitVec 8 × BitVec 8)) (ins : Nat → BitVec 8 × BitVec 8) (n : Nat) :
    (chipRunEth ins (specAfterEth pre) n).chip = chipRun ins (specRun {} pre) n := by
  rw [chipRunEth_chip, specRunEth_chip]

/-- **The RTL's pins with the serializer.** On run-mode cycle `n` after any prefix, the RTL's
    `{uio_out, uo_out}` and `uio_oe` are those of the chip with its serializer. No hypothesis
    about the serializer. -/
theorem rtl_pins_eth (pre : List (BitVec 8 × BitVec 8)) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (n : Nat) :
    (rtlOut ins (rtlAfterEth pre) n).bvs 8 "uio_out" ++ (rtlOut ins (rtlAfterEth pre) n).bvs 8 "uo_out" =
      pinsOutEth (chipRunEth ins (specAfterEth pre) n) ∧
    (rtlOut ins (rtlAfterEth pre) n).bvs 8 "uio_oe" =
      (chipOutputsEth (chipRunEth ins (specAfterEth pre) n) false).uioOe := by
  have h := chip_step_outputs (run_rel_eth_N ins _ _ (chip_refines pre) n) (ins n).1 (ins n).2
  have hc : Sig.cfgMode (ins n).1 = false := by
    have := hrun n; unfold runMode at this; simp [Sig.cfgMode, this]
  rw [hc] at h
  obtain ⟨h1, h2, h3⟩ := h
  unfold rtlOut
  rw [h1, h2, h3]
  exact ⟨rfl, rfl⟩

/-- **Every RTL pin, serializer enabled or not.** On run-mode cycle `n` after any prefix, physical
    pin `p` of the RTL shows the serializer's TX+ / TX- (output enable set) if the serializer owns
    its logical source on that cycle, and otherwise exactly the spec chip's (`stepChip`, no
    serializer) pin. -/
theorem rtl_pin_eth (pre : List (BitVec 8 × BitVec 8)) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (n p : Nat) (hp : p < 16) :
    let e := (chipRunEth ins (specAfterEth pre) n).eth
    let s := selEntry (specRun {} pre).outSel64 p
    BitVec.extractLsb' p 1 ((rtlOut ins (rtlAfterEth pre) n).bvs 8 "uio_out" ++
        (rtlOut ins (rtlAfterEth pre) n).bvs 8 "uo_out") =
      (if ethOwns e s then BitVec.extractLsb' (s.toNat % 4) 1 (ethTxPair e)
       else BitVec.extractLsb' p 1 (pinsOut (chipRun ins (specRun {} pre) n))) ∧
    (8 ≤ p → BitVec.extractLsb' (p - 8) 1 ((rtlOut ins (rtlAfterEth pre) n).bvs 8 "uio_oe") =
      (if ethOwns e s then 1#1
       else BitVec.extractLsb' (p - 8) 1 (chipOutputs (chipRun ins (specRun {} pre) n) false).uioOe)) := by
  intro e s
  obtain ⟨ho, he⟩ := rtl_pins_eth pre ins hrun n
  have hsel : (chipRunEth ins (specAfterEth pre) n).chip.outSel64 = (specRun {} pre).outSel64 := by
    rw [chipRunEth_after]; exact (chipRun_cfg ins hrun _ n).2.2.2
  obtain ⟨q1, q2⟩ := pin_eth (chipRunEth ins (specAfterEth pre) n) p hp
  rw [hsel, chipRunEth_after] at q1 q2
  rw [ho, he]
  exact ⟨q1, q2⟩

/-- **Free pins are untouched.** If after the prefix the serializer can never own pin `p`'s
    logical source (`ethFree`), then on every later run-mode cycle the RTL's pin `p` (and its
    output enable) is exactly the spec chip's, as without the serializer. -/
theorem rtl_pin_free (pre : List (BitVec 8 × BitVec 8)) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (n p : Nat) (hp : p < 16)
    (hfree : ethFree (specAfterEth pre).eth (selEntry (specRun {} pre).outSel64 p)) :
    BitVec.extractLsb' p 1 ((rtlOut ins (rtlAfterEth pre) n).bvs 8 "uio_out" ++
        (rtlOut ins (rtlAfterEth pre) n).bvs 8 "uo_out") =
      BitVec.extractLsb' p 1 (pinsOut (chipRun ins (specRun {} pre) n)) ∧
    (8 ≤ p → BitVec.extractLsb' (p - 8) 1 ((rtlOut ins (rtlAfterEth pre) n).bvs 8 "uio_oe") =
      BitVec.extractLsb' (p - 8) 1 (chipOutputs (chipRun ins (specRun {} pre) n) false).uioOe) := by
  have hown : ethOwns (chipRunEth ins (specAfterEth pre) n).eth (selEntry (specRun {} pre).outSel64 p) = false :=
    not_owns_of_free (free_of_cfg (chipRunEth_cfg ins hrun _ n) hfree)
  obtain ⟨q1, q2⟩ := rtl_pin_eth pre ins hrun n p hp
  simp only [hown, Bool.false_eq_true, ↓reduceIte] at q1 q2
  exact ⟨q1, q2⟩

/-! ## Bit timing on the RTL's pins -/

/-- **10BASE-T bit cell on the RTL.** Suppose `t` run-mode cycles after the prefix the serializer
    is at the start of a bit of the preamble, data or FCS (`BitStart`), with half-bit lengths
    `h1, h2 ≥ 1`, and let `b` be the bit. Then on every physical pin `p` that the output crossbar
    routes from the serializer's TX+ (logical output `4·ovLane`), the RTL drives `~b` on cycles
    `t … t + h1 - 1` and `b` on cycles `t + h1 … t + h1 + h2 - 1`; a pin routed from TX-
    (`4·ovLane + 1`) carries the complement; for `uio` pins the output enable is set. Whatever
    the inputs and the lanes do. -/
theorem rtl_eth_bit_cell (pre : List (BitVec 8 × BitVec 8)) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (t : Nat)
    (hs : BitStart (unpackF (chipRunEth ins (specAfterEth pre) t).eth))
    (h1 : (unpackF (chipRunEth ins (specAfterEth pre) t).eth).h1 ≠ 0#5)
    (h2 : (unpackF (chipRunEth ins (specAfterEth pre) t).eth).h2 ≠ 0#5) :
    let f := unpackF (chipRunEth ins (specAfterEth pre) t).eth
    let b := BitVec.extractLsb' 0 1 f.sh
    let ov := EthTx.ovLane (specAfterEth pre).eth
    ∀ k, k < f.h1.toNat + f.h2.toNat → ∀ p, p < 16 →
      let pin := BitVec.extractLsb' p 1 ((rtlOut ins (rtlAfterEth pre) (t + k)).bvs 8 "uio_out" ++
        (rtlOut ins (rtlAfterEth pre) (t + k)).bvs 8 "uo_out")
      let lvl := if k < f.h1.toNat then ~~~b else b
      ((selEntry (specRun {} pre).outSel64 p).toNat = 4 * ov.toNat → pin = lvl) ∧
      ((selEntry (specRun {} pre).outSel64 p).toNat = 4 * ov.toNat + 1 → pin = ~~~lvl) ∧
      ((selEntry (specRun {} pre).outSel64 p).toNat / 4 = ov.toNat →
        (selEntry (specRun {} pre).outSel64 p).toNat % 4 < 2 → 8 ≤ p →
        BitVec.extractLsb' (p - 8) 1 ((rtlOut ins (rtlAfterEth pre) (t + k)).bvs 8 "uio_oe") = 1#1) := by
  intro f b ov k hk p hp
  -- the serializer was enabled all along (configuration constant in run mode)
  have hcfg_t := chipRunEth_cfg ins hrun (specAfterEth pre) t
  have hen0 : (unpackF (specAfterEth pre).eth).en = true := by
    have := hs.en; simp only [EthF.en, hcfg_t] at this; exact this
  -- the fields on cycle t + k
  have hF : unpackF (chipRunEth ins (specAfterEth pre) (t + k)).eth =
      runF (fun j => ethInOf (chipRun ins (specAfterEth pre).chip (j + t))) f k := by
    rw [chipRunEth_eth ins hrun _ hen0, EthTx.runF_add, ← chipRunEth_eth ins hrun _ hen0]
  obtain ⟨c1, c2, _⟩ := bit_cell (fun j => ethInOf (chipRun ins (specAfterEth pre).chip (j + t))) f hs h1 h2
  have hline : lineF (runF (fun j => ethInOf (chipRun ins (specAfterEth pre).chip (j + t))) f k) =
      (if k < f.h1.toNat then ~~~b else b) ∧
      activeF (runF (fun j => ethInOf (chipRun ins (specAfterEth pre).chip (j + t))) f k) = true := by
    by_cases hk1 : k < f.h1.toNat
    · simp only [hk1, ↓reduceIte]; exact c1 k hk1
    · simp only [hk1, ↓reduceIte]; exact c2 k (by omega) hk
  rw [← hF] at hline
  obtain ⟨hl, ha⟩ := hline
  rw [← ethTxLine_eq] at hl
  rw [← ethTxActive_eq] at ha
  have hov : EthTx.ovLane (chipRunEth ins (specAfterEth pre) (t + k)).eth = ov := by
    show EthTx.ovLane _ = EthTx.ovLane _
    rw [ovLane_cfg, ovLane_cfg, chipRunEth_cfg ins hrun]
  have owns : ∀ s : BitVec 4, s.toNat / 4 = ov.toNat → s.toNat % 4 < 2 →
      ethOwns (chipRunEth ins (specAfterEth pre) (t + k)).eth s = true := by
    intro s h1 h2
    simp only [ethOwns, ha, hov, h1, beq_self_eq_true, h2, decide_true, Bool.and_self]
  obtain ⟨q1, q2⟩ := rtl_pin_eth pre ins hrun (t + k) p hp
  refine ⟨fun hs0 => ?_, fun hs1 => ?_, fun hd hm h8 => ?_⟩
  · rw [owns _ (by omega) (by omega)] at q1
    simp only [↓reduceIte, hs0, Nat.mul_mod_right, ethTxPair_bit0] at q1
    rw [q1, hl]
  · rw [owns _ (by omega) (by omega)] at q1
    simp only [↓reduceIte, hs1] at q1
    rw [show (4 * ov.toNat + 1) % 4 = 1 by omega, ethTxPair_bit1] at q1
    rw [q1, hl]
  · have := q2 h8
    rw [owns _ hd hm] at this
    simpa using this

/-- **10 Mbit/s on the RTL's pins.** With the shipped configuration `h1 = 3, h2 = 2`, every bit
    of the preamble, data and FCS is 5 cycles on the RTL's TX+ pin (100 ns at 50 MHz): `~b` on
    cycles `t … t+2`, `b` on `t+3, t+4`. -/
theorem rtl_eth_bit_10M (pre : List (BitVec 8 × BitVec 8)) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (t : Nat)
    (hs : BitStart (unpackF (chipRunEth ins (specAfterEth pre) t).eth))
    (h1 : (unpackF (chipRunEth ins (specAfterEth pre) t).eth).h1 = 3#5)
    (h2 : (unpackF (chipRunEth ins (specAfterEth pre) t).eth).h2 = 2#5)
    (p : Nat) (hp : p < 16)
    (hsel : (selEntry (specRun {} pre).outSel64 p).toNat = 4 * (EthTx.ovLane (specAfterEth pre).eth).toNat) :
    ∀ k, k < 5 →
      BitVec.extractLsb' p 1 ((rtlOut ins (rtlAfterEth pre) (t + k)).bvs 8 "uio_out" ++
        (rtlOut ins (rtlAfterEth pre) (t + k)).bvs 8 "uo_out") =
      (if k < 3 then ~~~(BitVec.extractLsb' 0 1 (unpackF (chipRunEth ins (specAfterEth pre) t).eth).sh)
       else BitVec.extractLsb' 0 1 (unpackF (chipRunEth ins (specAfterEth pre) t).eth).sh) := by
  intro k hk
  have h := rtl_eth_bit_cell pre ins hrun t hs (by rw [h1]; decide) (by rw [h2]; decide) k
    (by rw [h1, h2]; simpa using hk) p hp
  simp only [h1, h2] at h
  exact h.1 hsel

end Plumb.Proofs.RtlEth
