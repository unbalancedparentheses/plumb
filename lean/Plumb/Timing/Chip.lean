import Plumb.Timing.RxSound
import Plumb.Timing.TxSound
import Plumb.Proofs.RtlFirmware

/-!
# Timing contracts on the chip and on the RTL (`Plumb.Timing.Chip`)

The checker's soundness theorems are about one lane (`runF`). These corollaries lift them, for
**every** program the checker accepts, to lane 0 of the whole-chip model (`chipRun`, via
`chip_lane0_eq_runF`) and to the LambdaHDL `PlumbCore` design (via the whole-chip refinement
`Rel` and `rtl_lane0_eq` / `rtl_uo_eq`), following the pattern of `chip_uartRx_frame` /
`rtl_uartRx_frame`, but with no per-program proof.

Assumptions are the usual ones for lane 0: run mode on every cycle, lane 0 enabled, instruction
memory 0 holding the program, and the reset (identity) input crossbar for the receiver / output
crossbar for the transmitter. Other lanes may run anything.
-/

namespace Plumb.Timing

open LambdaHDL Plumb.Spec Plumb.Firmware Plumb.Proofs Plumb.Proofs.Chip Plumb.Proofs.RtlFirmware

theorem pin_lt_four (p : BitVec 2) : p.toNat < 4 := p.isLt

/-- **Receiver contract on the chip.** If `checkRx rom c = true` and `rom` is loaded in lane 0,
    then for every transmitter period in range, phase and data, with `ui_in[pin]` carrying the
    frame up to cycle `D`: each sample reads its data bit into lane 0's carry, and lane 0 is back
    at its loop head, armed, on cycle `D`. -/
theorem chip_checkRx_sound {rom : BitVec 6 → BitVec 16} {c : RxContract}
    (h : checkRx rom c = true) {a b u v : Nat} (hb : 0 < b) (huv : u < v)
    (hlo : c.pLo.num * b ≤ a * c.pLo.den) (hhi : a * c.pHi.den ≤ c.pHi.num * b)
    (data : Nat → BitVec 1) (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (st : ChipState) (hen : lane0On st) (hrom : imem0Holds st rom)
    (hsel : st.inSel64 = identitySel64) (hs : RxReady c.pin c.head st.lane0) (D : Nat)
    (hD1 : cellOf a b u v (D - 1) < c.frameLen) (hD2 : c.frameLen ≤ cellOf a b u v D)
    (hline : ∀ d, d < D →
      BitVec.extractLsb' c.pin.toNat 1 (ins d).1 = frameBit c.nData data (cellOf a b u v d)) :
    (∀ k τ, (rxSamples rom c)[k]? = some τ → (chipRun ins st (τ + 1)).lane0.carry = data k) ∧
    RxReady c.pin c.head (chipRun ins st D).lane0 := by
  have hsim := chip_lane0_eq_runF rom ins hrun st hen hrom
  have hpin := chipLane0In_pin ins hrun st hsel
  have hl : ∀ d, d < D → getBit4 (chipLane0In ins st d).inPin c.pin =
      frameBit c.nData data (cellOf a b u v d) := by
    intro d hd
    rw [getBit4_eq]
    exact (hpin d _ (pin_lt_four c.pin)).trans (hline d hd)
  have hr := checkRx_sound h hb huv hlo hhi data (chipLane0In ins st) st.lane0 hs D hD1 hD2 hl
  refine ⟨fun k τ hk => ?_, ?_⟩
  · rw [hsim]; exact (hr.2.1 k τ hk).2.2
  · rw [hsim]; exact hr.2.2

/-- **Receiver contract on the RTL.** The same, about the `PlumbCore` design's lane 0 register:
    on cycle `D` it holds a lane state that is at its loop head and armed. -/
theorem rtl_checkRx_ready {rom : BitVec 6 → BitVec 16} {c : RxContract}
    (h : checkRx rom c = true) {a b u v : Nat} (hb : 0 < b) (huv : u < v)
    (hlo : c.pLo.num * b ≤ a * c.pLo.den) (hhi : a * c.pHi.den ≤ c.pHi.num * b)
    (data : Nat → BitVec 1) (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (st : ChipState) (m : ModState) (hR : Rel st m) (hen : lane0On st)
    (hrom : imem0Holds st rom) (hsel : st.inSel64 = identitySel64)
    (hs : RxReady c.pin c.head st.lane0) (D : Nat)
    (hD1 : cellOf a b u v (D - 1) < c.frameLen) (hD2 : c.frameLen ≤ cellOf a b u v D)
    (hline : ∀ d, d < D →
      BitVec.extractLsb' c.pin.toNat 1 (ins d).1 = frameBit c.nData data (cellOf a b u v d)) :
    ∃ L, (rtlRunN ins m D).regs.bvs 72 "lane0_st" = packLane L ∧ RxReady c.pin c.head L :=
  ⟨_, rtl_lane0_eq ins st m hR D,
    (chip_checkRx_sound h hb huv hlo hhi data ins hrun st hen hrom hsel hs D hD1 hD2 hline).2⟩

/-- **Transmitter contract on the chip.** If `checkTx rom c = true`, `rom` is loaded in lane 0 at
    its loop head (line idle high, driven), the output crossbar is the identity and byte `byte` is
    at the head of FIFO 0, then `uo_out[pin]` follows `txWave c byte t0` on every cycle up to `T`,
    where `(t0, T) = analyzeTx rom c`. -/
theorem chip_checkTx_sound {rom : BitVec 6 → BitVec 16} {c : TxContract}
    (h : checkTx rom c = true) (byte : BitVec 8) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState) (hen : lane0On st)
    (hrom : imem0Holds st rom) (hosel : st.outSel64 = identitySel64)
    (hs : TxReady c st.lane0) (hhead : rxFifoHead st.fifo0 = byte)
    (hvld : rxFifoValid st.fifo0 = 1#1) :
    ∃ t0 T, analyzeTx rom c = some (t0, T) ∧ t0 + c.frameLen * c.bitLen ≤ T ∧
      ∀ τ, τ ≤ T →
        BitVec.extractLsb' c.pin.toNat 1 (chipOutputs (chipRun ins st τ) false).uoOut =
          txWave c byte t0 τ := by
  obtain ⟨t0, T, hsch, hTF, hwave, -⟩ := checkTx_sound h byte (chipLane0In ins st) st.lane0 hs
    (by simpa [chipLane0In, lane0In, chipRun_zero] using hvld)
    (by simpa [chipLane0In, lane0In, chipRun_zero] using hhead)
  refine ⟨t0, T, hsch, hTF, fun τ hτ => ?_⟩
  rw [chip_uo_eq_runF rom ins hrun st hen hrom hosel τ c.pin.toNat (pin_lt_four c.pin), pinOut,
    ← getBit4_eq]
  exact (hwave τ hτ).1

/-- **Transmitter contract on the RTL's pin.** The same, about the `PlumbCore` design's
    `uo_out` port (the 10BASE-T serializer may be enabled, as long as it does not transmit on
    lane 0). -/
theorem rtl_checkTx_sound {rom : BitVec 6 → BitVec 16} {c : TxContract}
    (h : checkTx rom c = true) (byte : BitVec 8) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState) (m : ModState) (hR : Rel st m)
    (hsp : ethSparesLane0 m)
    (hen : lane0On st) (hrom : imem0Holds st rom) (hosel : st.outSel64 = identitySel64)
    (hs : TxReady c st.lane0) (hhead : rxFifoHead st.fifo0 = byte)
    (hvld : rxFifoValid st.fifo0 = 1#1) :
    ∃ t0 T, analyzeTx rom c = some (t0, T) ∧ t0 + c.frameLen * c.bitLen ≤ T ∧
      ∀ τ, τ ≤ T →
        BitVec.extractLsb' c.pin.toNat 1 ((rtlOut ins m τ).bvs 8 "uo_out") =
          txWave c byte t0 τ := by
  obtain ⟨t0, T, hsch, hTF, hw⟩ :=
    chip_checkTx_sound h byte ins hrun st hen hrom hosel hs hhead hvld
  refine ⟨t0, T, hsch, hTF, fun τ hτ => ?_⟩
  rw [rtl_uo_lane0_bit ins hrun st m hR hosel hsp τ c.pin.toNat (pin_lt_four c.pin)]
  exact hw τ hτ

end Plumb.Timing
