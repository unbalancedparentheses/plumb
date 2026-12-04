import Plumb.Timing.HostTx
import Plumb.Proofs.RtlEthTx

/-!
# The shipped 10BASE-T feeder, end to end (`Plumb.Proofs.EthFeeder`)

`eth_10m_serializer_tx.pasm` on lane 0 feeds the hardware serializer one byte per `HOST_TX`.
This file closes the hand-over hypothesis of the whole-frame theorem for that program:

1. **Cadence, by the checker.** `feeder_hostTx`: the `HOST_TX` cadence checker
   (`Plumb.Timing.HostTx`, sound for every program) accepts the program with the 60 events
   `feederEvs` (byte 0 on cycle 3, byte 1 on cycle 343, then every 40 or 41 cycles), evaluated
   in the kernel (`decide +kernel`).
2. **On the chip.** `chip_hostTx_push`: lane 0 of the chip publishes exactly the checked bytes,
   on the checked cycles, and nothing else, whatever the other lanes and the inputs do.
3. **Hand-over.** `sched_implies_SchedHyp`, for every program the checker accepts: if its
   cadence fits the serializer's bit period (`cadenceOk`, checked by evaluation), lane 0 runs it
   from reset and the serializer is configured for lane 0 and idle, then the lanes' offers
   satisfy `SchedHyp`, hence `FrameHyp`, from the cycle after the first `HOST_TX`.
   `feeder_schedHyp`: the instance for the feeder (`h1 = 3, h2 = 2`, from cycle 4).
4. **On the RTL's pins.** `rtl_eth_feeder_frame`: the `PlumbCore` RTL's TX+ pin carries the whole
   frame: 7×`0x55`, `0xD5`, the 60 bytes, the CRC-32 FCS, TP_IDL, then the pin is released.

Kernel-checked: no `bv_decide`, no `native_decide`.
-/

namespace Plumb.Proofs.EthFeeder

open LambdaHDL Plumb.Spec Plumb.Timing Plumb.Proofs Plumb.Proofs.Chip Plumb.Proofs.RtlFirmware
open Plumb.Proofs.EthTx Plumb.Proofs.RtlEth Plumb.Proofs.LaneIsolation

/-- The 60 bytes the feeder hands over: broadcast destination, source `02:50:4C:55:4D:42`,
    EtherType `0x88B5`, payload `00 .. 2D`. -/
def feederBytes : List (BitVec 8) :=
  [0xFF#8, 0xFF#8, 0xFF#8, 0xFF#8, 0xFF#8, 0xFF#8, 0x02#8, 0x50#8, 0x4C#8, 0x55#8, 0x4D#8,
   0x42#8, 0x88#8, 0xB5#8] ++ (List.range 46).map (BitVec.ofNat 8)

/-- The cycles (from the program's first instruction) on which it issues each `HOST_TX`. -/
def feederCycles : List Nat :=
  [3] ++ (List.range 5).map (fun k => 343 + 40 * k) ++
  [544, 584, 624, 664, 704, 744, 784, 824] ++ (List.range 46).map (fun k => 864 + 40 * k)

/-- The `HOST_TX` events: `(cycle, byte)`. -/
def feederEvs : List (Nat × BitVec 8) := feederCycles.zip feederBytes

/-- Run from reset to the parking loop `done` (word 38). -/
def feederContract : HostTxContract := ⟨38#6, 3000⟩

/-- **The feeder's cadence, by the verified checker** (kernel evaluation). -/
theorem feeder_hostTx :
    checkHostTx (Plumb.Firmware.romOf Plumb.Firmware.eth10mSerializerTx) feederContract
      feederEvs = true := by
  decide +kernel

theorem feederEvs_length : feederEvs.length = 60 := by decide

/-! ## On the chip -/

/-- **Lane 0 of the chip publishes what the checker proved**: if `checkHostTx rom c evs` accepts
    and lane 0 runs `rom` from its reset state, then after chip cycle `n` lane 0 publishes exactly
    `evAt evs n`, for every input and whatever the other lanes run. -/
theorem chip_hostTx_push {rom : BitVec 6 → BitVec 16} {c : HostTxContract}
    {evs : List (Nat × BitVec 8)} (hchk : checkHostTx rom c evs = true)
    (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (st : ChipState) (hen : lane0On st) (hrom : imem0Holds st rom)
    (hl : st.lane0 = {}) (n : Nat) :
    pushLane (chipRun ins st (n + 1)).lane0 = evAt evs n := by
  rw [chip_lane0_eq_runF _ ins hrun st hen hrom, hl]
  exact checkHostTx_sound hchk (approx_zero 0#8) _ n

theorem mask_lane0 : ∀ (L : BitVec 4) (a b c d : BitVec 1), BitVec.extractLsb' 0 1 L = 1#1 →
    ((1#4 &&& L &&& ((a ++ b) ++ (c ++ d))) == 0#4) = (d == 0#1) ∧
    (BitVec.extractLsb' 0 1 (1#4 &&& L &&& ((a ++ b) ++ (c ++ d))) == 1#1) = (d == 1#1) := by
  decide

/-- With source mask "lane 0 only" and lane 0 enabled, what the serializer takes is what lane 0
    publishes. -/
theorem pushOf_lane0 (cfg : BitVec 18) (hm : BitVec.extractLsb' 2 4 cfg = 1#4) (X : ChipState)
    (hen : BitVec.extractLsb' 0 1 X.laneEn = 1#1) :
    pushOf cfg (ethInOf X) = pushLane X.lane0 := by
  unfold pushOf ethInOf pushLane
  simp only [hm]
  obtain ⟨h1, h2⟩ := mask_lane0 X.laneEn X.lane3.hostTxVld X.lane2.hostTxVld X.lane1.hostTxVld
    X.lane0.hostTxVld hen
  rw [h1, h2]
  rcases Timing.bv1_cases X.lane0.hostTxVld with h | h <;> simp [h]

theorem stepF_idle (f : EthF) (i : EthIn) (hp : f.phase = 0#3) (hv : f.holdV = 0#1)
    (hpush : pushOf f.cfg i = none) :
    (stepF f i).phase = 0#3 ∧ (stepF f i).holdV = 0#1 ∧ (stepF f i).cfg = f.cfg := by
  rw [stepF_split', hpush]
  simp [stepF, noIn, hp, hv, latch]

/-- The serializer's fields after `n` run-mode cycles from the configuration `S`. -/
noncomputable abbrev fieldsAt (ins : Nat → BitVec 8 × BitVec 8) (S : ChipStateEth) (n : Nat) : EthF :=
  unpackF (chipRunEth ins S n).eth

/-- **A checked `HOST_TX` schedule discharges the hand-over hypothesis.** Lane 0 runs `rom` from
    its reset state, and the `HOST_TX` checker accepts it with events `evs` whose cadence fits the
    serializer's bit period (`cadenceOk`). The serializer is idle and empty, enabled with the FCS
    on, source mask lane 0, half-bits of at least one cycle. Then, with `t` the cycle after the
    first `HOST_TX` (when the serializer sees byte 0), the lanes' offers from `t` on satisfy
    `SchedHyp` for the bytes `evs.map Prod.snd`, and the block is idle up to `t`. -/
theorem sched_implies_SchedHyp {rom : BitVec 6 → BitVec 16} {c : HostTxContract}
    {evs : List (Nat × BitVec 8)} (hchk : checkHostTx rom c evs = true)
    (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (S : ChipStateEth) (hen : lane0On S.chip) (hrom : imem0Holds S.chip rom)
    (hl : S.chip.lane0 = {})
    (he : BitVec.extractLsb' 0 1 (unpackF S.eth).cfg = 1#1)
    (hf : BitVec.extractLsb' 1 1 (unpackF S.eth).cfg = 1#1)
    (hm : BitVec.extractLsb' 2 4 (unpackF S.eth).cfg = 1#4)
    (h1 : BitVec.extractLsb' 8 5 (unpackF S.eth).cfg ≠ 0#5)
    (h2 : BitVec.extractLsb' 13 5 (unpackF S.eth).cfg ≠ 0#5)
    (hidle : (unpackF S.eth).phase = 0#3) (hempty : (unpackF S.eth).holdV = 0#1)
    (hcad : cadenceOk (Bc (unpackF S.eth).cfg) evs = true) :
    SchedHyp (fun j => ethInOf (chipRun ins S.chip (j + (evCycle evs 0 + 1))))
      (fieldsAt ins S (evCycle evs 0 + 1)) (evs.map Prod.snd)
      (fun j => evCycle evs j - evCycle evs 0) ∧
    ∀ n, n ≤ evCycle evs 0 + 1 → (fieldsAt ins S n).phase = 0#3 := by
  obtain ⟨hne, hat, hwin⟩ := cadenceOk_spec hcad
  have hen0 : (unpackF S.eth).en = true := by simp [EthF.en, he]
  have hcfg : ∀ n, (fieldsAt ins S n).cfg = (unpackF S.eth).cfg :=
    fun n => chipRunEth_cfg ins hrun S n
  have hlane : ∀ n, BitVec.extractLsb' 0 1 (chipRun ins S.chip n).laneEn = 1#1 := by
    intro n; rw [(chipRun_cfg ins hrun _ n).2.1]; exact hen
  -- what the serializer is offered on chip cycle n
  have hpush : ∀ n, pushOf (unpackF S.eth).cfg (ethInOf (chipRun ins S.chip (n + 1))) =
      evAt evs n := by
    intro n
    rw [pushOf_lane0 _ hm _ (hlane _)]
    exact chip_hostTx_push hchk ins hrun S.chip hen hrom hl n
  have hpush0 : pushOf (unpackF S.eth).cfg (ethInOf (chipRun ins S.chip 0)) = none := by
    rw [pushOf_lane0 _ hm _ (hlane _)]
    show pushLane S.chip.lane0 = none
    rw [hl]; rfl
  have hnone : ∀ n, (∀ j, j < evs.length → evCycle evs j ≠ n) → evAt evs n = none := by
    intro n hn
    cases he' : evAt evs n with
    | none => rfl
    | some v =>
      obtain ⟨j, hj, hj'⟩ := evAt_mem _ _ _ he'
      exact absurd hj' (hn j hj)
  -- up to the cycle after the first `HOST_TX`: nothing offered, the block stays idle and empty
  have hrunF : ∀ n, fieldsAt ins S n =
      EthTx.runF (fun k => ethInOf (chipRun ins S.chip k)) (unpackF S.eth) n :=
    fun n => chipRunEth_eth ins hrun S hen0 n
  have hidleT : ∀ n, n ≤ evCycle evs 0 + 1 →
      (fieldsAt ins S n).phase = 0#3 ∧ (fieldsAt ins S n).holdV = 0#1 := by
    intro n hn
    induction n with
    | zero => exact ⟨hidle, hempty⟩
    | succ n ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      rw [hrunF] at a b ⊢
      rw [EthTx.runF_succ']
      have hp : pushOf (EthTx.runF (fun k => ethInOf (chipRun ins S.chip k)) (unpackF S.eth) n).cfg
          (ethInOf (chipRun ins S.chip n)) = none := by
        rw [← hrunF, hcfg]
        cases n with
        | zero => exact hpush0
        | succ m =>
          rw [hpush m]
          exact hnone m (fun j hj e => by have := (hat j hj).2; omega)
      obtain ⟨x, y, -⟩ := stepF_idle _ _ a b hp
      exact ⟨x, y⟩
  obtain ⟨hphT, hvT⟩ := hidleT _ (Nat.le_refl _)
  have hlen : (evs.map Prod.snd).length = evs.length := List.length_map ..
  refine ⟨⟨by simp [hcfg, he], by rw [hcfg]; exact hf, by rw [hcfg]; exact h1,
    by rw [hcfg]; exact h2, hphT, hvT, by rw [hlen]; exact hne, Nat.sub_self _,
    fun j hj => ?_, fun j hj => ?_, fun k hk => ?_⟩, fun n hn => (hidleT n hn).1⟩
  · -- windows
    have := hwin j (by rw [hlen] at hj; exact hj)
    simp only [Tq, hcfg]
    exact this
  · -- byte j is offered on its cycle
    have hj' : j < evs.length := by rw [hlen] at hj; exact hj
    obtain ⟨hp, h0⟩ := hat j hj'
    show pushOf (fieldsAt ins S _).cfg
      (ethInOf (chipRun ins S.chip (evCycle evs j - evCycle evs 0 + (evCycle evs 0 + 1)))) = _
    rw [hcfg, show evCycle evs j - evCycle evs 0 + (evCycle evs 0 + 1) = evCycle evs j + 1 by
      omega, hpush, hp]
    simp [evByte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj']
  · -- and nothing else
    show pushOf (fieldsAt ins S _).cfg (ethInOf (chipRun ins S.chip (k + (evCycle evs 0 + 1)))) = none
    rw [hcfg, show k + (evCycle evs 0 + 1) = (k + evCycle evs 0) + 1 by omega, hpush]
    exact hnone _ (fun j hj e => hk j (by rw [hlen]; exact hj) (by omega))

/-! ## The shipped feeder -/

theorem feeder_cadence : cadenceOk 5 feederEvs = true := by decide

theorem feederEvs_bytes : feederEvs.map Prod.snd = feederBytes := by decide

theorem feederEvs_first : evCycle feederEvs 0 = 3 := by decide

/-- **The feeder discharges the hand-over hypothesis** (from cycle 4, when the serializer sees
    byte 0), with the serializer configured for lane 0, `h1 = 3, h2 = 2`, FCS on, idle. -/
theorem feeder_schedHyp (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (S : ChipStateEth) (hen : lane0On S.chip)
    (hrom : imem0Holds S.chip (Plumb.Firmware.romOf Plumb.Firmware.eth10mSerializerTx))
    (hl : S.chip.lane0 = {})
    (he : BitVec.extractLsb' 0 1 (unpackF S.eth).cfg = 1#1)
    (hf : BitVec.extractLsb' 1 1 (unpackF S.eth).cfg = 1#1)
    (hm : BitVec.extractLsb' 2 4 (unpackF S.eth).cfg = 1#4)
    (h1 : BitVec.extractLsb' 8 5 (unpackF S.eth).cfg = 3#5)
    (h2 : BitVec.extractLsb' 13 5 (unpackF S.eth).cfg = 2#5)
    (hidle : (unpackF S.eth).phase = 0#3) (hempty : (unpackF S.eth).holdV = 0#1) :
    SchedHyp (fun j => ethInOf (chipRun ins S.chip (j + 4))) (fieldsAt ins S 4) feederBytes
      (fun j => evCycle feederEvs j - evCycle feederEvs 0) ∧
    ∀ n, n ≤ 4 → (fieldsAt ins S n).phase = 0#3 := by
  have hB : Bc (unpackF S.eth).cfg = 5 := by simp only [Bc, h1, h2]; rfl
  have := sched_implies_SchedHyp feeder_hostTx ins hrun S hen hrom hl he hf hm
    (by rw [h1]; decide) (by rw [h2]; decide) hidle hempty (by rw [hB]; exact feeder_cadence)
  rw [feederEvs_bytes, feederEvs_first] at this
  exact this

/-- The frame on the wire: CRC-32 of the 60 bytes, as the FCS. -/
theorem feeder_crc32 : crc32 feederBytes = 0xD1CC7123#32 := by
  set_option maxRecDepth 100000 in rfl

/-- The whole-frame statement with the shipped bit timing filled in (`B = 5`, `h1 = 3`, TP_IDL 13
    cycles, 72 bytes on the wire), for any pin trace `P` starting at frame cycle `t = 4`. -/
theorem concretize (P L : Nat → BitVec 1) (cfg : BitVec 18) (fb : List (BitVec 8))
    (hB : Bc cfg = 5) (hH : h1n cfg = 3) (hI : idlLen cfg = 13) (hL : fb.length = 72)
    (r1 : ∀ q, q < fb.length → ∀ i, i < 8 → ∀ k, k < Bc cfg →
      P (4 + (Tq cfg q + i * Bc cfg + k)) = lvl cfg (BitVec.extractLsb' i 1 (fb.getD q 0#8)) k)
    (r2 : ∀ k, k < idlLen cfg → P (4 + (Tq cfg fb.length + k)) = 1#1)
    (r3 : P (4 + (Tq cfg fb.length + idlLen cfg)) = L (4 + (Tq cfg fb.length + idlLen cfg))) :
    (∀ q, q < 72 → ∀ i, i < 8 → ∀ k, k < 5 →
      P (6 + 40 * q + 5 * i + k) =
        if k < 3 then ~~~(BitVec.extractLsb' i 1 (fb.getD q 0#8))
        else BitVec.extractLsb' i 1 (fb.getD q 0#8)) ∧
    (∀ k, k < 13 → P (2886 + k) = 1#1) ∧ P 2899 = L 2899 := by
  refine ⟨fun q hq i hi k hk => ?_, fun k hk => ?_, ?_⟩
  · have := r1 q (by omega) i hi k (by omega)
    rw [hB] at this
    unfold lvl at this
    rw [hH] at this
    rw [show 4 + (Tq cfg q + i * 5 + k) = 6 + 40 * q + 5 * i + k by
      simp only [Tq, hB]; omega] at this
    exact this
  · have := r2 k (by omega)
    rw [show 4 + (Tq cfg fb.length + k) = 2886 + k by simp only [Tq, hB, hL]; omega] at this
    exact this
  · rw [show 4 + (Tq cfg fb.length + idlLen cfg) = 2899 by simp only [Tq, hB, hL, hI]] at r3
    exact r3

/-- **The shipped feeder and the serializer put a correct 10BASE-T frame on the RTL's pins.**
    After any prefix that leaves lane 0 in its reset state with `eth_10m_serializer_tx` in
    instruction memory 0 and enabled, and the serializer idle and empty, enabled with the FCS on,
    source mask lane 0, `h1 = 3, h2 = 2`: on every run-mode cycle `c` after the prefix, every
    physical pin `p` routed from TX+ (logical output `4·ovLane`) shows
    * the lanes' pin (no serializer) on cycles `0 … 5`;
    * frame byte `q < 72` of `frameBytes feederBytes` (7×`0x55`, `0xD5`, the 60 bytes,
      the four FCS bytes of `crc32 feederBytes`), bit `i` LSB first, on cycles
      `6 + 40q + 5i … + 4`: `~b` for 3 cycles, then `b` for 2 (100 ns per bit at 50 MHz);
    * high for the 13 cycles of TP_IDL after the last bit;
    * the lanes' pin again on the next cycle (the serializer released it).
    Whatever the inputs and the other lanes do. No hand-over hypothesis: the cadence is proved
    by the `HOST_TX` checker. -/
theorem rtl_eth_feeder_frame (pre : List (BitVec 8 × BitVec 8)) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1)
    (hen : lane0On (specAfterEth pre).chip)
    (hrom : imem0Holds (specAfterEth pre).chip
      (Plumb.Firmware.romOf Plumb.Firmware.eth10mSerializerTx))
    (hl : (specAfterEth pre).chip.lane0 = {})
    (he : BitVec.extractLsb' 0 1 (unpackF (specAfterEth pre).eth).cfg = 1#1)
    (hf : BitVec.extractLsb' 1 1 (unpackF (specAfterEth pre).eth).cfg = 1#1)
    (hm : BitVec.extractLsb' 2 4 (unpackF (specAfterEth pre).eth).cfg = 1#4)
    (h1 : BitVec.extractLsb' 8 5 (unpackF (specAfterEth pre).eth).cfg = 3#5)
    (h2 : BitVec.extractLsb' 13 5 (unpackF (specAfterEth pre).eth).cfg = 2#5)
    (hidle : (unpackF (specAfterEth pre).eth).phase = 0#3)
    (hempty : (unpackF (specAfterEth pre).eth).holdV = 0#1)
    (p : Nat) (hp : p < 16) :
    let ov := EthTx.ovLane (specAfterEth pre).eth
    let sel := (selEntry (specRun {} pre).outSel64 p).toNat
    let pin := fun c => BitVec.extractLsb' p 1 ((rtlOut ins (rtlAfterEth pre) c).bvs 8 "uio_out" ++
        (rtlOut ins (rtlAfterEth pre) c).bvs 8 "uo_out")
    let lanes := fun c => BitVec.extractLsb' p 1 (pinsOut (chipRun ins (specRun {} pre) c))
    let fb := frameBytes feederBytes
    sel = 4 * ov.toNat →
    (∀ c, c < 6 → pin c = lanes c) ∧
    (∀ q, q < 72 → ∀ i, i < 8 → ∀ k, k < 5 →
      pin (6 + 40 * q + 5 * i + k) =
        if k < 3 then ~~~(BitVec.extractLsb' i 1 (fb.getD q 0#8))
        else BitVec.extractLsb' i 1 (fb.getD q 0#8)) ∧
    (∀ k, k < 13 → pin (2886 + k) = 1#1) ∧
    pin 2899 = lanes 2899 := by
  intro ov sel pin lanes fb hsel
  obtain ⟨hS, hidle4⟩ := feeder_schedHyp ins hrun (specAfterEth pre) hen hrom hl he hf hm h1 h2
    hidle hempty
  have R := rtl_eth_frame pre ins hrun 4 feederBytes hS.frame p hp hsel
  obtain ⟨r0, r1, r2, r3⟩ := R
  have hcfg : (unpackF (chipRunEth ins (specAfterEth pre) 4).eth).cfg =
      (unpackF (specAfterEth pre).eth).cfg := chipRunEth_cfg ins hrun _ 4
  have hB : Bc (unpackF (chipRunEth ins (specAfterEth pre) 4).eth).cfg = 5 := by
    simp only [Bc, hcfg, h1, h2]; rfl
  have hI : idlLen (unpackF (chipRunEth ins (specAfterEth pre) 4).eth).cfg = 13 := by
    simp only [idlLen, hlen, hcfg, h1, h2]; rfl
  have hH : h1n (unpackF (chipRunEth ins (specAfterEth pre) 4).eth).cfg = 3 := by
    simp only [h1n, hcfg, h1]; rfl
  have hL : (frameBytes feederBytes).length = 72 := by decide
  have hen0 : (unpackF (specAfterEth pre).eth).en = true := by simp [EthF.en, he]
  refine ⟨fun c hc => ?_, ?_⟩
  · by_cases h4 : c < 4
    · have D := (rtl_eth_drive pre ins hrun 0 hen0 c p hp).2
      have hF : EthTx.runF (fun j => ethInOf (chipRun ins (specAfterEth pre).chip (j + 0)))
          (unpackF (chipRunEth ins (specAfterEth pre) 0).eth) c =
          unpackF (chipRunEth ins (specAfterEth pre) c).eth := by
        show EthTx.runF _ (unpackF (specAfterEth pre).eth) c = _
        rw [chipRunEth_eth ins hrun _ hen0]; rfl
      have hact : activeF (unpackF (chipRunEth ins (specAfterEth pre) c).eth) = false := by
        simp [activeF, hidle4 c (by omega)]
      rw [hF] at D
      have := D hact
      simp only [Nat.zero_add] at this
      exact this
    · have := r0 (c - 4) (by omega)
      dsimp only at this
      rw [show 4 + (c - 4) = c by omega] at this
      exact this
  · dsimp only at r1 r2 r3
    refine concretize (fun c => BitVec.extractLsb' p 1 ((rtlOut ins (rtlAfterEth pre) c).bvs 8 "uio_out" ++
        (rtlOut ins (rtlAfterEth pre) c).bvs 8 "uo_out"))
      (fun c => BitVec.extractLsb' p 1 (pinsOut (chipRun ins (specRun {} pre) c))) _ (frameBytes feederBytes) hB hH hI hL
      ?_ ?_ ?_
    · exact r1
    · exact r2
    · exact r3

end Plumb.Proofs.EthFeeder
