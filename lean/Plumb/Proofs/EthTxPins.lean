import Plumb.Spec.SystemEth
import Plumb.Proofs.LaneIsolation
import Plumb.Proofs.EthTxTiming
import Plumb.Proofs.EthTxProofs

/-!
# The 10BASE-T serializer on the chip model (`Plumb.Proofs.EthTxPins`)

The chip with its serializer (`stepChipEth`, `chipOutputsEth`) in run mode, with the serializer
enabled or not. Kernel-checked: no `bv_decide`.

* The serializer never feeds back: the chip part of a run is `chipRun` (`chipRunEth_chip`). In run
  mode its configuration is constant (`chipRunEth_cfg`), and when enabled its fields follow
  `runF` on the lanes' registered `HOST_TX` (`chipRunEth_eth`).
* **Who drives a pin** (`pin_eth`): each physical output pin shows what the chip without the
  serializer shows (`pinsOut`), unless the serializer *owns* its logical source (`ethOwns`: it
  is active and the source is output 0 or 1 of its TX lane), in which case the pin carries TX+ or
  TX- with its output enable set. A pin whose source the serializer can never own (`ethFree`)
  stays a lane pin for the whole run (`free_of_cfg`, `not_owns_of_free`).
-/

namespace Plumb.Proofs.EthTx

open Plumb.Spec Plumb.Firmware Plumb.Proofs Plumb.Proofs.LaneIsolation
/-! ## Run mode on the chip with the serializer -/

/-- What the lanes present to the serializer: lane enables and each lane's registered
    `hostTxVld` / `hostTx`. -/
def ethInOf (s : ChipState) : EthIn :=
  { laneEn := s.laneEn,
    vld := (s.lane3.hostTxVld ++ s.lane2.hostTxVld) ++ (s.lane1.hostTxVld ++ s.lane0.hostTxVld),
    d0 := s.lane0.hostTx, d1 := s.lane1.hostTx, d2 := s.lane2.hostTx, d3 := s.lane3.hostTx }

theorem ethTxNext_run (s : ChipState) (e : BitVec 83) (ui : BitVec 8) (h : runMode ui) :
    ∃ c, ethTxNext s e ui = ethTxStep e true false c false (ethInOf s).laneEn (ethInOf s).vld
      (ethInOf s).d0 (ethInOf s).d1 (ethInOf s).d2 (ethInOf s).d3 := by
  have hc : (BitVec.extractLsb' 7 1 ui == 1#1) = false := by
    unfold runMode at h; rw [h]; decide
  exact ⟨BitVec.extractLsb' 0 18 (BitVec.extractLsb' 0 31 s.cfgShift ++ BitVec.extractLsb' 5 1 ui),
    by simp only [ethTxNext, hc, Bool.false_and, Bool.not_false, ethInOf]⟩

/-- The chip with its serializer run for `n` cycles with `rst_n = 1`. -/
noncomputable def chipRunEth : (Nat → BitVec 8 × BitVec 8) → ChipStateEth → Nat → ChipStateEth
  | _, S, 0 => S
  | ins, S, n + 1 => chipRunEth (fun k => ins (k + 1)) (stepChipEth S true (ins 0).1 (ins 0).2) n

/-- The serializer never feeds back: the chip part of the run is `chipRun`. -/
theorem chipRunEth_chip (ins : Nat → BitVec 8 × BitVec 8) (S : ChipStateEth) (n : Nat) :
    (chipRunEth ins S n).chip = chipRun ins S.chip n := by
  induction n generalizing ins S with
  | zero => rfl
  | succ n ih => rw [chipRunEth, ih, chipRun_succ]; rfl

theorem stepChipEth_eth (S : ChipStateEth) (ui uio : BitVec 8) :
    (stepChipEth S true ui uio).eth = ethTxNext S.chip S.eth ui := rfl

/-- In run mode the serializer's configuration is constant. -/
theorem chipRunEth_cfg (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (S : ChipStateEth) (n : Nat) : (unpackF (chipRunEth ins S n).eth).cfg = (unpackF S.eth).cfg := by
  induction n generalizing ins S with
  | zero => rfl
  | succ n ih =>
    rw [chipRunEth, ih _ (fun k => hrun (k + 1)), stepChipEth_eth]
    obtain ⟨c, hc⟩ := ethTxNext_run S.chip S.eth (ins 0).1 (hrun 0)
    rw [hc]
    exact ethTxStep_run_cfg _ _ (ethInOf S.chip)

/-- In run mode, with the serializer enabled, its fields follow `runF` on the lanes' inputs. -/
theorem chipRunEth_eth (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (S : ChipStateEth) (hen : (unpackF S.eth).en = true) (n : Nat) :
    unpackF (chipRunEth ins S n).eth =
      runF (fun k => ethInOf (chipRun ins S.chip k)) (unpackF S.eth) n := by
  induction n generalizing ins S with
  | zero => rfl
  | succ n ih =>
    obtain ⟨c, hc⟩ := ethTxNext_run S.chip S.eth (ins 0).1 (hrun 0)
    have hstep : unpackF (stepChipEth S true (ins 0).1 (ins 0).2).eth =
        stepF (unpackF S.eth) (ethInOf S.chip) := by
      rw [stepChipEth_eth, hc]; exact ethTxStep_run _ _ (ethInOf S.chip) hen
    have hen' : (unpackF (stepChipEth S true (ins 0).1 (ins 0).2).eth).en = true := by
      rw [hstep]; exact hen
    rw [chipRunEth, ih _ (fun k => hrun (k + 1)) _ hen', hstep]
    rfl

/-! ## Pins -/

/-- The serializer owns logical output `s` (`4·lane + pin`): it is active and `s` is output 0
    (TX+) or 1 (TX-) of its TX lane. -/
def ethOwns (e : BitVec 83) (s : BitVec 4) : Bool :=
  ethTxActive e && (s.toNat / 4 == (EthTx.ovLane e).toNat) && decide (s.toNat % 4 < 2)

theorem mux16_ethOverride (e : BitVec 83) (base : BitVec 16) (v : BitVec 2) (s : BitVec 4) :
    mux16 (ethOverride e base v) s =
      if ethOwns e s then BitVec.extractLsb' (s.toNat % 4) 1 v else mux16 base s := by
  unfold ethOverride ethOwns EthTx.ovLane
  cases ethTxActive e
  · simp
  · simp only [Bool.true_and, ↓reduceIte]
    generalize BitVec.extractLsb' 6 2 e = o
    have ho : o = 0#2 ∨ o = 1#2 ∨ o = 2#2 ∨ o = 3#2 := by bv_omega
    rcases ho with rfl | rfl | rfl | rfl <;>
    rcases Plumb.Proofs.BitLemmas.bv4_cases s with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reduceDiv,
      beq_self_eq_true, ↓reduceIte, Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_eq_true,
      decide_true, decide_false, Nat.reducePow, Nat.reduceBEq, mux16] <;>
    plumb_bv_bits

/-- The 16 physical output pins `{uio_out, uo_out}` of the chip with the serializer, run mode. -/
def pinsOutEth (S : ChipStateEth) : BitVec 16 :=
  (chipOutputsEth S false).uioOut ++ (chipOutputsEth S false).uoOut

theorem pinsEth_route (S : ChipStateEth) :
    pinsOutEth S = route16Fast (ethOverride S.eth (allOut S.chip) (ethTxPair S.eth)) S.chip.outSel64 ∧
    (chipOutputsEth S false).uioOe =
      BitVec.extractLsb' 8 8 (route16Fast (ethOverride S.eth (allOe S.chip) 3#2) S.chip.outSel64) := by
  simp only [pinsOutEth, chipOutputsEth, Bool.false_eq_true, ↓reduceIte, allOut, allOe]
  exact ⟨split16 _, by first | rfl | trivial⟩

theorem owns_lt2 {e : BitVec 83} {s : BitVec 4} (h : ethOwns e s = true) : s.toNat % 4 < 2 := by
  simp only [ethOwns, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem bit_three (j : Nat) (h : j < 2) : BitVec.extractLsb' j 1 (3#2) = 1#1 := by
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> decide

/-- **Who drives a pin.** Physical pin `p`, in run mode, shows the serializer's TX+ / TX- (with
    `uio_oe` set) when the serializer owns its logical source, and otherwise exactly what the
    chip without the serializer shows. -/
theorem pin_eth (S : ChipStateEth) (p : Nat) (hp : p < 16) :
    BitVec.extractLsb' p 1 (pinsOutEth S) =
      (if ethOwns S.eth (selEntry S.chip.outSel64 p)
       then BitVec.extractLsb' ((selEntry S.chip.outSel64 p).toNat % 4) 1 (ethTxPair S.eth)
       else BitVec.extractLsb' p 1 (pinsOut S.chip)) ∧
    (8 ≤ p → BitVec.extractLsb' (p - 8) 1 (chipOutputsEth S false).uioOe =
      (if ethOwns S.eth (selEntry S.chip.outSel64 p) then 1#1
       else BitVec.extractLsb' (p - 8) 1 (chipOutputs S.chip false).uioOe)) := by
  obtain ⟨ho, he⟩ := pinsEth_route S
  obtain ⟨ho', he'⟩ := pins_route S.chip
  refine ⟨?_, fun h8 => ?_⟩
  · rw [ho, route16Fast_bit _ _ p hp, mux16_ethOverride, ho', route16Fast_bit _ _ p hp]
  · rw [he, hi_bit _ p h8 hp, route16Fast_bit _ _ p hp, mux16_ethOverride, he', hi_bit _ p h8 hp,
      route16Fast_bit _ _ p hp]
    split
    · next h => exact bit_three _ (owns_lt2 h)
    · rfl

theorem ethTxPair_bit0 (e : BitVec 83) : BitVec.extractLsb' 0 1 (ethTxPair e) = ethTxLine e := by
  unfold ethTxPair; plumb_bv_bits

theorem ethTxPair_bit1 (e : BitVec 83) : BitVec.extractLsb' 1 1 (ethTxPair e) = ~~~(ethTxLine e) := by
  unfold ethTxPair; plumb_bv_bits

/-! ## Free pins -/

/-- The serializer can never own logical output `s`: it is disabled, or `s` belongs to another
    lane, or `s` is output 2 or 3 of a lane. Stated on the serializer register; in run mode it
    stays true (the configuration is constant). -/
def ethFree (e : BitVec 83) (s : BitVec 4) : Prop :=
  EthTx.en e = false ∨ (EthTx.ovLane e).toNat ≠ s.toNat / 4 ∨ 2 ≤ s.toNat % 4

theorem en_cfg (e : BitVec 83) : EthTx.en e = (unpackF e).en := by
  have : BitVec.extractLsb' 0 1 e = BitVec.extractLsb' 0 1 (BitVec.extractLsb' 0 18 e) := by plumb_bv_bits
  simp only [EthTx.en, EthF.en, unpackF, this]

theorem ovLane_cfg (e : BitVec 83) :
    EthTx.ovLane e = BitVec.extractLsb' 6 2 (unpackF e).cfg := by
  simp only [EthTx.ovLane, unpackF]; plumb_bv_bits

theorem free_of_cfg {e e' : BitVec 83} (hc : (unpackF e').cfg = (unpackF e).cfg) {s : BitVec 4}
    (h : ethFree e s) : ethFree e' s := by
  unfold ethFree at *
  rw [en_cfg, ovLane_cfg, EthF.en, hc]
  rw [en_cfg, ovLane_cfg, EthF.en] at h
  exact h

theorem not_owns_of_free {e : BitVec 83} {s : BitVec 4} (h : ethFree e s) : ethOwns e s = false := by
  unfold ethFree at h
  unfold ethOwns
  rcases h with h | h | h
  · rw [ethTxActive_of_off e h]; rfl
  · cases ethTxActive e <;> simp [Ne.symm h]
  · cases ethTxActive e <;> simp <;> omega

end Plumb.Proofs.EthTx
