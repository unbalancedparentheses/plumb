import Plumb.Proofs.RtlFirmware
import Plumb.Proofs.LaneIsolation
import Plumb.Proofs.RtlEthTx

/-!
# Lane isolation and exact block timing on the RTL (`Plumb.Proofs.RtlLaneIsolation`)

Lifts the program-generic theorems of `Plumb.Proofs.LaneIsolation` and
`Plumb.Proofs.ExactTiming` to the `PlumbCore` LambdaHDL design, through the whole-chip refinement
`Plumb.Proofs.Chip.chip_refines` (`PlumbCore` from reset tracks `stepChip` from reset, cycle for
cycle).

Every theorem here is about the RTL started from reset (`initDesignState plumbDesign`), driven by
an arbitrary prefix `pre` (any host configuration / program load / run, with `rst_n = 1`) and then
by a run-mode input stream `ins`. Conclusions are about the RTL's own registers (`lane{i}_st`,
`codec_st`) and output ports (`uo_out`, `uio_out`, `uio_oe`). Hypotheses about the state reached
after the prefix, and about the event bus / codec response, are stated on `specRun {} pre` — the
`stepChip` state that `chip_refines` proves the RTL is in (`Rel`).
-/

namespace Plumb.Proofs.RtlLane

open LambdaHDL Plumb.Spec Plumb.RTL Plumb.Firmware Plumb.Proofs Plumb.Proofs.Chip
open Plumb.Proofs.RtlFirmware Plumb.Proofs.LaneIsolation Plumb.Proofs.ExactTiming
open Plumb.Proofs.EthTx (ethFree)
open Plumb.Proofs.RtlEth (rtl_pin_free)

/-- The `PlumbCore` register holding lane `i`'s 72-bit state. -/
def laneReg : Fin 4 → String
  | 0 => "lane0_st" | 1 => "lane1_st" | 2 => "lane2_st" | 3 => "lane3_st"

theorem rel_lane {s : ChipState} {m : ModState} (hR : Rel s m) (i : Fin 4) :
    m.regs.bvs 72 (laneReg i) = packLane (laneOf s i) := by
  revert i
  apply fin4_cases
  · exact hR.lane0
  · exact hR.lane1
  · exact hR.lane2
  · exact hR.lane3

/-- The spec chip after prefix `pre` from reset. -/
noncomputable abbrev specAfter (pre : List (BitVec 8 × BitVec 8)) : ChipState := specRun {} pre
/-- The `PlumbCore` RTL after the same prefix from reset. -/
noncomputable abbrev rtlAfter (pre : List (BitVec 8 × BitVec 8)) : ModState :=
  rtlRun (initDesignState plumbDesign) pre

/-- The prefix leaves the RTL related to the spec chip (`chip_refines`, chip part). -/
theorem refines_chip (pre : List (BitVec 8 × BitVec 8)) : Rel (specAfter pre) (rtlAfter pre) := by
  have h := (chip_refines pre).chip
  rw [specRunEth_chip] at h
  exact h

/-- The 10BASE-T serializer is disabled after the prefix (it is at reset; only SPI command `0x9`
    enables it). With it enabled, the lane named by its configuration does not own its TX pins
    during a frame, and the frame carries bytes from the lanes its source mask selects. -/
abbrev ethOffAfter (pre : List (BitVec 8 × BitVec 8)) : Prop := EthTx.en (specRunEth {} pre).eth = false

/-- The RTL's lane `i` register, `n` cycles after the prefix, is the packed spec lane. -/
theorem rtl_lane_reg (pre : List (BitVec 8 × BitVec 8)) (ins : Nat → BitVec 8 × BitVec 8)
    (i : Fin 4) (n : Nat) :
    (rtlRunN ins (rtlAfter pre) n).regs.bvs 72 (laneReg i) =
      packLane (laneOf (chipRun ins (specAfter pre) n) i) :=
  rel_lane (run_rel_N ins _ _ (refines_chip pre) n) i

/-- The RTL's 16 output pins `{uio_out, uo_out}` and `uio_oe` on run-mode cycle `n` after the
    prefix are those of the spec chip. -/
theorem rtl_pins (pre : List (BitVec 8 × BitVec 8)) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (hoff : ethOffAfter pre) (n : Nat) :
    (rtlOut ins (rtlAfter pre) n).bvs 8 "uio_out" ++ (rtlOut ins (rtlAfter pre) n).bvs 8 "uo_out" =
      pinsOut (chipRun ins (specAfter pre) n) ∧
    (rtlOut ins (rtlAfter pre) n).bvs 8 "uio_oe" =
      (chipOutputs (chipRun ins (specAfter pre) n) false).uioOe := by
  have hoffR : ethOffReg (rtlAfter pre) := by
    unfold ethOffReg; rw [(chip_refines pre).eth]; exact hoff
  have h := chip_step_outputs
    (S := ⟨chipRun ins (specAfter pre) n, (rtlRunN ins (rtlAfter pre) n).regs.bvs 83 "eth_st"⟩)
    ⟨run_rel_N ins _ _ (refines_chip pre) n, rfl⟩ (ins n).1 (ins n).2
  have hc : Sig.cfgMode (ins n).1 = false := by
    have := hrun n; unfold runMode at this; simp [Sig.cfgMode, this]
  rw [hc, Plumb.Proofs.EthTx.chipOutputsEth_off
    ⟨chipRun ins (specAfter pre) n, (rtlRunN ins (rtlAfter pre) n).regs.bvs 83 "eth_st"⟩ _
    (run_eth_off ins hrun _ _ (refines_chip pre) hoffR n)] at h
  obtain ⟨h1, h2, h3⟩ := h
  unfold rtlOut
  rw [h1, h2, h3]
  exact ⟨rfl, rfl⟩

/-- **Lane timing isolation on the RTL (non-interference).** Take two runs of the `PlumbCore` RTL
    from reset, with arbitrary prefixes `preA`, `preB` (so arbitrary, different programs and states
    in the other lanes, codec, other FIFOs), followed by the same run-mode input stream `ins`.
    Suppose that after the prefixes lane `i`'s local state (core, instruction memory, FIFO,
    enable) and the host-interface registers agree, and that on every later cycle the event bus
    agrees whenever lane `i` executes `WAITEVT` and the codec response agrees whenever lane `i`
    executes `CODEC`. Then on every cycle:
    * the RTL register `lane{i}_st` is identical in the two runs, and
    * every physical output pin the output crossbar routes from lane `i` (and, for `uio` pins, its
      output enable) has the same value in the two runs, provided both runs have the same output
      crossbar and in neither run can the 10BASE-T serializer take that pin over (`ethFree`: the
      serializer is disabled, or transmits on another lane, or the pin is lane output 2 or 3).
      The serializer may be enabled and sending frames in either run. -/
theorem rtl_lane_noninterference (i : Fin 4) (preA preB : List (BitVec 8 × BitVec 8))
    (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (h0 : localOf (specAfter preA) i = localOf (specAfter preB) i)
    (hh : HostAgree (specAfter preA) (specAfter preB))
    (hevt : ∀ k, readsEvt (localOf (chipRun ins (specAfter preA) k) i) = true →
      evtBusOf (chipRun ins (specAfter preA) k) = evtBusOf (chipRun ins (specAfter preB) k))
    (hcod : ∀ k, issuesCodec (localOf (chipRun ins (specAfter preA) k) i) = true →
      (sharedCodec (chipRun ins (specAfter preA) k)).2 = (sharedCodec (chipRun ins (specAfter preB) k)).2)
    (n : Nat) :
    (rtlRunN ins (rtlAfter preA) n).regs.bvs 72 (laneReg i) =
      (rtlRunN ins (rtlAfter preB) n).regs.bvs 72 (laneReg i) ∧
    ((specAfter preA).outSel64 = (specAfter preB).outSel64 →
      ∀ p, p < 16 → (selEntry (specAfter preA).outSel64 p).toNat / 4 = i.val →
      ethFree (specRunEth {} preA).eth (selEntry (specAfter preA).outSel64 p) →
      ethFree (specRunEth {} preB).eth (selEntry (specAfter preA).outSel64 p) →
      BitVec.extractLsb' p 1 ((rtlOut ins (rtlAfter preA) n).bvs 8 "uio_out" ++
          (rtlOut ins (rtlAfter preA) n).bvs 8 "uo_out") =
        BitVec.extractLsb' p 1 ((rtlOut ins (rtlAfter preB) n).bvs 8 "uio_out" ++
          (rtlOut ins (rtlAfter preB) n).bvs 8 "uo_out") ∧
      (8 ≤ p → BitVec.extractLsb' (p - 8) 1 ((rtlOut ins (rtlAfter preA) n).bvs 8 "uio_oe") =
        BitVec.extractLsb' (p - 8) 1 ((rtlOut ins (rtlAfter preB) n).bvs 8 "uio_oe"))) := by
  have hl := lane_noninterference_same_inputs i ins hrun _ _ h0 hh hevt hcod n
  have hlane : laneOf (chipRun ins (specAfter preA) n) i = laneOf (chipRun ins (specAfter preB) n) i :=
    congrArg LaneLocal.lane hl
  refine ⟨by rw [rtl_lane_reg, rtl_lane_reg, hlane], fun hsel p hp hsrc hfA hfB => ?_⟩
  have sA := (chipRun_cfg ins hrun (specAfter preA) n).2.2.2
  have sB := (chipRun_cfg ins hrun (specAfter preB) n).2.2.2
  obtain ⟨oA, eA⟩ := rtl_pin_free preA ins hrun n p hp hfA
  obtain ⟨oB, eB⟩ := rtl_pin_free preB ins hrun n p hp (by rw [← hsel]; exact hfB)
  have h := pin_from_lane _ _ i p hp (by rw [sA, sB, hsel]) (by rw [sA]; exact hsrc) hlane
  refine ⟨?_, fun h8 => ?_⟩
  · rw [oA, oB]; exact h.1
  · rw [eA h8, eB h8]; exact h.2 h8

/-- **Corollary on the RTL: a lane without `CODEC` and `WAITEVT` is independent of all other
    lanes.** Two RTL runs from reset with arbitrary prefixes, then the same run-mode input stream:
    if after the prefixes lane `i`'s local state and the host-interface registers agree and lane
    `i`'s program contains no `CODEC` and no `WAITEVT`, then lane `i`'s RTL register and every
    output pin routed from lane `i` are identical on every cycle — no hypothesis at all about the
    other lanes, the codec or the event bus. -/
theorem rtl_lane_isolated_without_shared (i : Fin 4) (preA preB : List (BitVec 8 × BitVec 8))
    (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (h0 : localOf (specAfter preA) i = localOf (specAfter preB) i)
    (hh : HostAgree (specAfter preA) (specAfter preB))
    (hprog : NoSharedOps (imemOf (specAfter preA) i)) (n : Nat) :
    (rtlRunN ins (rtlAfter preA) n).regs.bvs 72 (laneReg i) =
      (rtlRunN ins (rtlAfter preB) n).regs.bvs 72 (laneReg i) ∧
    ((specAfter preA).outSel64 = (specAfter preB).outSel64 →
      ∀ p, p < 16 → (selEntry (specAfter preA).outSel64 p).toNat / 4 = i.val →
      ethFree (specRunEth {} preA).eth (selEntry (specAfter preA).outSel64 p) →
      ethFree (specRunEth {} preB).eth (selEntry (specAfter preA).outSel64 p) →
      BitVec.extractLsb' p 1 ((rtlOut ins (rtlAfter preA) n).bvs 8 "uio_out" ++
          (rtlOut ins (rtlAfter preA) n).bvs 8 "uo_out") =
        BitVec.extractLsb' p 1 ((rtlOut ins (rtlAfter preB) n).bvs 8 "uio_out" ++
          (rtlOut ins (rtlAfter preB) n).bvs 8 "uo_out") ∧
      (8 ≤ p → BitVec.extractLsb' (p - 8) 1 ((rtlOut ins (rtlAfter preA) n).bvs 8 "uio_oe") =
        BitVec.extractLsb' (p - 8) 1 ((rtlOut ins (rtlAfter preB) n).bvs 8 "uio_oe"))) := by
  apply rtl_lane_noninterference i preA preB ins hrun h0 hh
  · intro k hk
    have him := (chipRun_imem i ins hrun (specAfter preA) k).1
    simp only [readsEvt, localOf, him, Bool.and_eq_true, beq_iff_eq] at hk
    exact absurd hk.2 (hprog _).2
  · intro k hk
    have him := (chipRun_imem i ins hrun (specAfter preA) k).1
    simp only [issuesCodec, localOf, him, Bool.and_eq_true, beq_iff_eq] at hk
    exact absurd hk.2 (hprog _).1

/-- **Codec collision on the RTL.** On run-mode cycle `n` after the prefix, if lane `j` is the
    lowest lane executing `CODEC`, the RTL's `codec_st` register on the next cycle holds the result
    of lane `j`'s request alone; any higher lane executing `CODEC` on the same cycle is dropped
    (and, by `codec_never_stalls`, still retires in one cycle with lane `j`'s response). -/
theorem rtl_codec_winner (pre : List (BitVec 8 × BitVec 8)) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (n : Nat) (j : Fin 4)
    (hj : issuesCodec (localOf (chipRun ins (specAfter pre) n) j) = true)
    (hlow : ∀ l : Fin 4, l < j → issuesCodec (localOf (chipRun ins (specAfter pre) n) l) = false) :
    let st := chipRun ins (specAfter pre) n
    (rtlRunN ins (rtlAfter pre) (n + 1)).regs.bvs 80 "codec_st" =
      packCodec (stepCodec true st.codec (codecReq st j).2.1 (codecReq st j).2.2.1
        (codecReq st j).2.2.2).1 := by
  intro st
  rw [(run_rel_N ins _ _ (refines_chip pre) (n + 1)).codec, chipRun_succ',
    stepChip_codec _ _ _ (hrun n), sharedCodec_winner _ j hj hlow]

/-- **Exact timing of every straight-line block, on the RTL.** After any prefix from reset, if in
    the reached state lane `i` is enabled, sits at `pc = p` with no pending delay, and its
    instruction memory holds straight-line instructions `I 0 .. I (k-1)` at `p .. p+k-1`, then
    while the chip stays in run mode the `PlumbCore` register `lane{i}_st` has, for every `j ≤ k`,
    `pc = p + j` and `delay = 0` at exactly cycle `issueTime I j = Σ_{l<j} (1 + d_l)`, and on the
    cycles `issueTime I j + m` (`1 ≤ m ≤ d_j + 1`) `pc = p + j + 1` and `delay = d_j + 1 - m`
    (stalled for `m ≤ d_j`). Whatever runs in the other lanes and whatever the pins, events, host
    and codec do. -/
theorem rtl_block_exact_timing (i : Fin 4) (pre : List (BitVec 8 × BitVec 8))
    (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (hen : enOf (specAfter pre) i = true)
    (I : Nat → BitVec 16) (k : Nat) (p : BitVec 6)
    (hblk : ∀ j, j < k → readIMem (imemOf (specAfter pre) i) (p + BitVec.ofNat 6 j) = I j)
    (hsl : ∀ j, j < k → StraightLine (I j))
    (hpc : (laneOf (specAfter pre) i).pc = p) (hd : (laneOf (specAfter pre) i).delay = 0#8) :
    (∀ j, j ≤ k →
      BitVec.extractLsb' 0 6 ((rtlRunN ins (rtlAfter pre) (issueTime I j)).regs.bvs 72 (laneReg i)) =
        p + BitVec.ofNat 6 j ∧
      BitVec.extractLsb' 46 8 ((rtlRunN ins (rtlAfter pre) (issueTime I j)).regs.bvs 72 (laneReg i)) =
        0#8) ∧
    (∀ j, j < k → ∀ m, 1 ≤ m → m ≤ (inlineDelay (I j)).toNat + 1 →
      BitVec.extractLsb' 0 6 ((rtlRunN ins (rtlAfter pre) (issueTime I j + m)).regs.bvs 72 (laneReg i)) =
        p + BitVec.ofNat 6 (j + 1) ∧
      (BitVec.extractLsb' 46 8
        ((rtlRunN ins (rtlAfter pre) (issueTime I j + m)).regs.bvs 72 (laneReg i))).toNat =
        (inlineDelay (I j)).toNat + 1 - m) := by
  obtain ⟨h1, h2⟩ := chip_block_exact_timing i ins hrun _ hen I k p hblk hsl hpc hd
  refine ⟨fun j hj => ?_, fun j hj m hm1 hm2 => ?_⟩
  · rw [rtl_lane_reg, lane_pc, lane_delay]; exact h1 j hj
  · rw [rtl_lane_reg, lane_pc, lane_delay]; exact h2 j hj m hm1 hm2

end Plumb.Proofs.RtlLane
