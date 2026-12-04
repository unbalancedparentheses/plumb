import Plumb.Timing.Sched
import Plumb.Proofs.RtlLaneIsolation

/-!
# Edge schedules on the chip and on the RTL, any lane (`Plumb.Timing.SchedChip`)

Lifts `Plumb.Timing.cert_sound` / `sched_edge` from one lane (`runF`) to **any lane `i`** of the
whole-chip model (`chipRun`, through `LaneIsolation.lane_trajectory`: lane `i` is `runF` on its own
program and the environment the chip presents it) and to the LambdaHDL `PlumbCore` design (through
the whole-chip refinement, `RtlLane.rtl_lane_reg` / `rtl_pins`), as `rtl_block_exact_timing` does.

Nothing is assumed about the other three lanes: their programs and states are arbitrary. The
lane-level theorem already holds for every input sequence, so the event bus and codec response
(the two cross-lane channels, `LaneIsolation`) need no hypothesis. The only hypothesis on the
environment is `ValidAssum` (FIFO non-empty at the `HOST_RX` addresses in `sp.valid`), here stated
on lane `i`'s FIFO; it is vacuous for `sp.valid = []`.

* `chip_cert_sound`: on every cycle, lane `i` of the chip is described by a certificate node whose
  intervals contain its segment offset and gap (`chipMon`).
* `chip_sched_edge`: every change of a physical output pin routed from lane `i` (value, or for a
  `uio` pin its output enable) between cycles `τ` and `τ + 1` comes from a pin write lane `i` issued
  at `τ`, at a node whose intervals contain the write's segment offset and gap.
* `rtl_cert_sound`, `rtl_sched_edge`: the same on the RTL register `lane{i}_st` and on the RTL's
  `uo_out` / `uio_out` / `uio_oe` ports, after any prefix from reset.
-/

namespace Plumb.Timing

open LambdaHDL Plumb.Spec Plumb.Firmware Plumb.Proofs Plumb.Proofs.Chip Plumb.Proofs.RtlFirmware
open Plumb.Proofs.LaneIsolation Plumb.Proofs.RtlLane

/-- Lane `i` of a run-mode chip run is the single-lane runner on its program and the inputs the
    chip presents it. -/
theorem chip_lane_runF (i : Fin 4) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState) (hen : enOf st i = true) (n : Nat) :
    laneOf (chipRun ins st n) i =
      runF (readIMem (imemOf st i)) (localIn (localOf st i) (envAt i ins st)) (laneOf st i) n := by
  have := congrArg LaneLocal.lane (lane_trajectory i ins hrun st n)
  exact this.trans (runLocal_lane _ _ hen n)

/-- The monitor of lane `i` along a chip run. -/
noncomputable def chipMon (rom : BitVec 6 → BitVec 16) (sp : Spec) (ins : Nat → BitVec 8 × BitVec 8)
    (st : ChipState) (i : Fin 4) (m0 : Mon) : Nat → Mon :=
  monRun rom sp (localIn (localOf st i) (envAt i ins st)) (laneOf st i) m0

/-- The FIFO assumption on the chip: whenever lane `i` issues the instruction at an address in
    `sp.valid`, its host RX FIFO holds a byte. -/
def ChipValid (sp : Spec) (ins : Nat → BitVec 8 × BitVec 8) (st : ChipState) (i : Fin 4) : Prop :=
  ∀ τ, (laneOf (chipRun ins st τ) i).delay = 0#8 →
    sp.valid.contains (laneOf (chipRun ins st τ) i).pc = true →
    rxFifoValid (fifoOf (chipRun ins st τ) i) = 1#1

theorem chipValid_lane {sp : Spec} {ins : Nat → BitVec 8 × BitVec 8} {st : ChipState} {i : Fin 4}
    (hrun : ∀ k, runMode (ins k).1) (hen : enOf st i = true) (rom : BitVec 6 → BitVec 16)
    (hrom : readIMem (imemOf st i) = rom) (hv : ChipValid sp ins st i) :
    ValidAssum rom sp (localIn (localOf st i) (envAt i ins st)) (laneOf st i) := by
  intro τ hd hc
  have hl := chip_lane_runF i ins hrun st hen τ
  rw [hrom] at hl
  rw [← hl] at hd hc
  have hf := congrArg LaneLocal.fifo (lane_trajectory i ins hrun st τ)
  show rxFifoValid (runLocal (localOf st i) (envAt i ins st) τ).fifo = 1#1
  rw [← hf]
  exact hv τ hd hc

/-- **Certificate soundness on the chip, any lane.** -/
theorem chip_cert_sound (i : Fin 4) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState) (hen : enOf st i = true)
    {rom : BitVec 6 → BitVec 16} (hrom : readIMem (imemOf st i) = rom) {sp : Spec}
    {get : Nat → Option Node} {nodes : List Node} (hc : CertOk rom sp get nodes) {n0 : Node}
    (hn0 : n0 ∈ nodes)
    {byte : BitVec 8} (hA0 : Approx byte n0.st (laneOf st i)) {m0 : Mon} (hm0 : n0.Holds m0)
    (hv : ChipValid sp ins st i) (τ : Nat) :
    ∃ n ∈ nodes, n.Desc (laneOf (chipRun ins st τ) i)
      (chipMon rom sp ins st i m0 τ) := by
  rw [chip_lane_runF i ins hrun st hen τ, hrom]
  exact cert_soundG hc hn0 hA0 hm0 (chipValid_lane hrun hen rom hrom hv) τ

/-- A physical output pin routed from lane `i` depends only on lane `i`'s `outPin` / `outOe`
    (`LaneIsolation.pin_from_lane`, with only those two fields equal). -/
theorem pin_from_lane_out (stA stB : ChipState) (i : Fin 4) (p : Nat) (hp : p < 16)
    (hsel : stA.outSel64 = stB.outSel64) (hsrc : (selEntry stA.outSel64 p).toNat / 4 = i.val)
    (ho : (laneOf stA i).outPin = (laneOf stB i).outPin)
    (he : (laneOf stA i).outOe = (laneOf stB i).outOe) :
    BitVec.extractLsb' p 1 (pinsOut stA) = BitVec.extractLsb' p 1 (pinsOut stB) ∧
    (8 ≤ p → BitVec.extractLsb' (p - 8) 1 (chipOutputs stA false).uioOe =
      BitVec.extractLsb' (p - 8) 1 (chipOutputs stB false).uioOe) := by
  obtain ⟨hoA, heA⟩ := pins_route stA
  obtain ⟨hoB, heB⟩ := pins_route stB
  obtain ⟨nA, mA⟩ := allOut_nib stA i
  obtain ⟨nB, mB⟩ := allOut_nib stB i
  refine ⟨?_, fun h8 => ?_⟩
  · rw [hoA, hoB, route16Fast_bit _ _ p hp, route16Fast_bit _ _ p hp, ← hsel]
    apply mux16_nib
    rw [hsrc, nA, nB, ho]
  · rw [heA, heB, hi_bit _ p h8 hp, hi_bit _ p h8 hp, route16Fast_bit _ _ p hp,
      route16Fast_bit _ _ p hp, ← hsel]
    apply mux16_nib
    rw [hsrc, mA, mB, he]

/-- A pin routed from lane `i` changes between `τ` and `τ + 1`. -/
def PinChanges (st : ChipState) (ins : Nat → BitVec 8 × BitVec 8) (p τ : Nat) : Prop :=
  BitVec.extractLsb' p 1 (pinsOut (chipRun ins st (τ + 1))) ≠
      BitVec.extractLsb' p 1 (pinsOut (chipRun ins st τ)) ∨
    (8 ≤ p ∧ BitVec.extractLsb' (p - 8) 1 (chipOutputs (chipRun ins st (τ + 1)) false).uioOe ≠
      BitVec.extractLsb' (p - 8) 1 (chipOutputs (chipRun ins st τ) false).uioOe)

/-- **The edge schedule on the chip's pins, any lane.** Every change of a physical output pin
    routed from lane `i` (its value, or for `uio` pins its output enable) between cycle `τ` and
    `τ + 1` comes from a pin write lane `i` issued at `τ`, at a certificate node at that address
    whose intervals contain the write's segment offset and gap, whatever the other lanes run. -/
theorem chip_sched_edge (i : Fin 4) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState) (hen : enOf st i = true)
    {rom : BitVec 6 → BitVec 16} (hrom : readIMem (imemOf st i) = rom) {sp : Spec}
    {get : Nat → Option Node} {nodes : List Node} (hc : CertOk rom sp get nodes) {n0 : Node}
    (hn0 : n0 ∈ nodes)
    {byte : BitVec 8} (hA0 : Approx byte n0.st (laneOf st i)) {m0 : Mon} (hm0 : n0.Holds m0)
    (hv : ChipValid sp ins st i) (p : Nat) (hp : p < 16)
    (hsrc : (selEntry st.outSel64 p).toNat / 4 = i.val) (τ : Nat) (hch : PinChanges st ins p τ) :
    (laneOf (chipRun ins st τ) i).delay = 0#8 ∧
    isWrite (rom (laneOf (chipRun ins st τ) i).pc) = true ∧
    ∃ n ∈ nodes, n.st.pc = (laneOf (chipRun ins st τ) i).pc ∧ n.st.delay = 0#8 ∧
      n.Holds (chipMon rom sp ins st i m0 τ) := by
  have hl := chip_lane_runF i ins hrun st hen
  have hlane : (laneOf (chipRun ins st (τ + 1)) i).outPin ≠ (laneOf (chipRun ins st τ) i).outPin ∨
      (laneOf (chipRun ins st (τ + 1)) i).outOe ≠ (laneOf (chipRun ins st τ) i).outOe := by
    refine Classical.byContradiction fun hn => ?_
    simp only [not_or, Classical.not_not] at hn
    have s1 := (chipRun_cfg ins hrun st (τ + 1)).2.2.2
    have s0 := (chipRun_cfg ins hrun st τ).2.2.2
    have := pin_from_lane_out (chipRun ins st (τ + 1)) (chipRun ins st τ) i p hp (by rw [s1, s0])
      (by rw [s1]; exact hsrc) hn.1 hn.2
    rcases hch with h | ⟨h8, h⟩
    · exact h this.1
    · exact h (this.2 h8)
  rw [hl (τ + 1), hl τ, hrom] at hlane
  have := sched_edgeG hc hn0 hA0 hm0 (chipValid_lane hrun hen rom hrom hv) τ hlane
  rw [hl τ, hrom]
  exact this

/-- **Certificate soundness on the RTL, any lane.** After any prefix from reset, while the chip
    stays in run mode, the `PlumbCore` register `lane{i}_st` holds, on every cycle, a lane state
    described by a certificate node whose intervals contain lane `i`'s segment offset and gap. -/
theorem rtl_cert_sound (i : Fin 4) (pre : List (BitVec 8 × BitVec 8))
    (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (hen : enOf (specAfter pre) i = true)
    {rom : BitVec 6 → BitVec 16} (hrom : readIMem (imemOf (specAfter pre) i) = rom) {sp : Spec}
    {get : Nat → Option Node} {nodes : List Node} (hc : CertOk rom sp get nodes) {n0 : Node}
    (hn0 : n0 ∈ nodes)
    {byte : BitVec 8} (hA0 : Approx byte n0.st (laneOf (specAfter pre) i)) {m0 : Mon}
    (hm0 : n0.Holds m0) (hv : ChipValid sp ins (specAfter pre) i) (τ : Nat) :
    ∃ L, (rtlRunN ins (rtlAfter pre) τ).regs.bvs 72 (laneReg i) = packLane L ∧
      ∃ n ∈ nodes, n.Desc L
        (chipMon rom sp ins (specAfter pre) i m0 τ) :=
  ⟨_, rtl_lane_reg pre ins i τ,
    chip_cert_sound i ins hrun _ hen hrom hc hn0 hA0 hm0 hv τ⟩

/-- **The edge schedule on the RTL's pins, any lane.** After any prefix from reset, every change of
    an RTL output pin (`{uio_out, uo_out}` bit `p`, or `uio_oe` bit `p - 8`) routed from lane `i`
    between run-mode cycles `τ` and `τ + 1` comes from a pin write lane `i` issued at `τ`, at a
    certificate node whose intervals contain the write's segment offset and gap. As in
    `RtlLaneIsolation`, the 10BASE-T serializer is disabled after the prefix (`ethOffAfter`): while
    it runs a frame it, not the lane, owns the lane's TX pins. -/
theorem rtl_sched_edge (i : Fin 4) (pre : List (BitVec 8 × BitVec 8))
    (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (hoff : ethOffAfter pre)
    (hen : enOf (specAfter pre) i = true)
    {rom : BitVec 6 → BitVec 16} (hrom : readIMem (imemOf (specAfter pre) i) = rom) {sp : Spec}
    {get : Nat → Option Node} {nodes : List Node} (hc : CertOk rom sp get nodes) {n0 : Node}
    (hn0 : n0 ∈ nodes)
    {byte : BitVec 8} (hA0 : Approx byte n0.st (laneOf (specAfter pre) i)) {m0 : Mon}
    (hm0 : n0.Holds m0) (hv : ChipValid sp ins (specAfter pre) i) (p : Nat) (hp : p < 16)
    (hsrc : (selEntry (specAfter pre).outSel64 p).toNat / 4 = i.val) (τ : Nat)
    (hch : BitVec.extractLsb' p 1 ((rtlOut ins (rtlAfter pre) (τ + 1)).bvs 8 "uio_out" ++
          (rtlOut ins (rtlAfter pre) (τ + 1)).bvs 8 "uo_out") ≠
        BitVec.extractLsb' p 1 ((rtlOut ins (rtlAfter pre) τ).bvs 8 "uio_out" ++
          (rtlOut ins (rtlAfter pre) τ).bvs 8 "uo_out") ∨
      (8 ≤ p ∧ BitVec.extractLsb' (p - 8) 1 ((rtlOut ins (rtlAfter pre) (τ + 1)).bvs 8 "uio_oe") ≠
        BitVec.extractLsb' (p - 8) 1 ((rtlOut ins (rtlAfter pre) τ).bvs 8 "uio_oe"))) :
    BitVec.extractLsb' 46 8 ((rtlRunN ins (rtlAfter pre) τ).regs.bvs 72 (laneReg i)) = 0#8 ∧
    isWrite (rom (BitVec.extractLsb' 0 6 ((rtlRunN ins (rtlAfter pre) τ).regs.bvs 72 (laneReg i)))) =
      true ∧
    ∃ n ∈ nodes,
      n.st.pc = BitVec.extractLsb' 0 6 ((rtlRunN ins (rtlAfter pre) τ).regs.bvs 72 (laneReg i)) ∧
      n.st.delay = 0#8 ∧ n.Holds (chipMon rom sp ins (specAfter pre) i m0 τ) := by
  obtain ⟨o1, e1⟩ := rtl_pins pre ins hrun hoff (τ + 1)
  obtain ⟨o0, e0⟩ := rtl_pins pre ins hrun hoff τ
  rw [o1, o0, e1, e0] at hch
  have := chip_sched_edge i ins hrun _ hen hrom hc hn0 hA0 hm0 hv p hp hsrc τ hch
  rw [rtl_lane_reg, lane_pc, lane_delay]
  exact this

end Plumb.Timing
