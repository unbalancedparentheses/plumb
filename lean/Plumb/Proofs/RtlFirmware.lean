import Plumb.Proofs.ChipRefinement
import Plumb.Proofs.ChipFirmware
import Plumb.Proofs.EthTxPins

/-!
# Firmware to RTL pins (`Plumb.Proofs.RtlFirmware`)

Composes the whole-chip refinement (`Plumb.Proofs.Chip`: the `PlumbCore` RTL refines `stepChip`)
with the shipped-firmware theorems lifted to `stepChip` (`Plumb.Proofs.ChipFirmware`). The result
is stated about the LambdaHDL design `plumbDesign` itself: its `uo_out` port, cycle by cycle.
-/

namespace Plumb.Proofs.RtlFirmware

open LambdaHDL Plumb.Spec Plumb.RTL Plumb.Firmware Plumb.Proofs Plumb.Proofs.Chip

/-- The `PlumbCore` RTL after `n` cycles, feeding cycle `k` the inputs `ins k` (same indexing as
    `chipRun`). -/
noncomputable def rtlRunN : (Nat → BitVec 8 × BitVec 8) → ModState → Nat → ModState
  | _, m, 0 => m
  | ins, m, n + 1 => rtlRunN (fun k => ins (k + 1)) (stepDesign plumbDesign m (inEnvOf (ins 0).1 (ins 0).2)).1 n

/-- The RTL's output ports during cycle `t` (state after `t` cycles, inputs `ins t`). -/
noncomputable def rtlOut (ins : Nat → BitVec 8 × BitVec 8) (m : ModState) (t : Nat) : HEnv :=
  (stepDesign plumbDesign (rtlRunN ins m t) (inEnvOf (ins t).1 (ins t).2)).2

theorem run_rel_N (ins : Nat → BitVec 8 × BitVec 8) (s : ChipState) (m : ModState)
    (hR : Rel s m) (n : Nat) : Rel (chipRun ins s n) (rtlRunN ins m n) := by
  induction n generalizing ins s m with
  | zero => exact hR
  | succ n ih => exact ih _ _ _ (chip_step_rel hR (ins 0).1 (ins 0).2)

/-- The RTL's 10BASE-T serializer is disabled (its reset state; only SPI command `0x9` in
    configuration mode enables it). -/
abbrev ethOffReg (m : ModState) : Prop := EthTx.en (m.regs.bvs 83 "eth_st") = false

/-- In run mode a disabled serializer stays disabled. -/
theorem run_eth_off (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (s : ChipState) (m : ModState) (hR : Rel s m) (hoff : ethOffReg m) (n : Nat) :
    ethOffReg (rtlRunN ins m n) := by
  induction n generalizing ins s m with
  | zero => exact hoff
  | succ n ih =>
    refine ih (fun k => ins (k + 1)) (fun k => hrun (k + 1)) _ _ (chip_step_rel hR (ins 0).1 (ins 0).2) ?_
    have hc : (BitVec.extractLsb' 7 1 (ins 0).1 == 1#1) = false := by
      have := hrun 0; unfold runMode at this; simp [this]
    unfold ethOffReg
    rw [F_eth hR (ins 0).1 (ins 0).2 rfl]
    exact Plumb.Proofs.EthTx.ethTxNext_off _ _ _ hc hoff

/-- On every cycle, the RTL's `uo_out` equals the spec chip's `uo_out` in run mode (with the
    serializer disabled, so the lanes own the pins). -/
theorem rtl_uo_eq (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (s : ChipState) (m : ModState) (hR : Rel s m) (hoff : ethOffReg m) (t : Nat) :
    (rtlOut ins m t).bvs 8 "uo_out" = (chipOutputs (chipRun ins s t) false).uoOut := by
  have h := (chip_step_outputs (S := ⟨chipRun ins s t, (rtlRunN ins m t).regs.bvs 83 "eth_st"⟩)
    ⟨run_rel_N ins s m hR t, rfl⟩ (ins t).1 (ins t).2).1
  have hc : Sig.cfgMode (ins t).1 = false := by
    have := hrun t; unfold runMode at this; simp [Sig.cfgMode, this]
  rw [hc, Plumb.Proofs.EthTx.chipOutputsEth_off
    ⟨chipRun ins s t, (rtlRunN ins m t).regs.bvs 83 "eth_st"⟩ _ (run_eth_off ins hrun s m hR hoff t)] at h
  rw [rtlOut]
  exact h

/-- The RTL's 10BASE-T serializer does not transmit on lane 0: it is disabled, or its TX lane is
    another lane. It may be enabled and sending frames on another lane's pins. -/
abbrev ethSparesLane0 (m : ModState) : Prop :=
  EthTx.en (m.regs.bvs 83 "eth_st") = false ∨ EthTx.ovLane (m.regs.bvs 83 "eth_st") ≠ 0#2

/-- In run mode the RTL serializer's configuration is constant. -/
theorem run_eth_cfg (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (s : ChipState) (m : ModState) (hR : Rel s m) (n : Nat) :
    (Plumb.Proofs.EthTx.unpackF ((rtlRunN ins m n).regs.bvs 83 "eth_st")).cfg =
      (Plumb.Proofs.EthTx.unpackF (m.regs.bvs 83 "eth_st")).cfg := by
  induction n generalizing ins s m with
  | zero => rfl
  | succ n ih =>
    refine (ih (fun k => ins (k + 1)) (fun k => hrun (k + 1)) _ _
      (chip_step_rel hR (ins 0).1 (ins 0).2)).trans ?_
    rw [F_eth hR (ins 0).1 (ins 0).2 rfl]
    obtain ⟨c, hc⟩ := Plumb.Proofs.EthTx.ethTxNext_run s _ (ins 0).1 (hrun 0)
    rw [hc]
    exact Plumb.Proofs.EthTx.ethTxStep_run_cfg _ _ _

theorem free_lane0 (e : BitVec 83)
    (h : EthTx.en e = false ∨ EthTx.ovLane e ≠ 0#2) (j : Nat) (hj : j < 4) :
    Plumb.Proofs.EthTx.ethFree e (Plumb.Proofs.LaneIsolation.selEntry identitySel64 j) := by
  unfold Plumb.Proofs.EthTx.ethFree
  rw [Plumb.Proofs.LaneIsolation.selEntry_identity j (by omega), show j / 4 = 0 by omega]
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl fun h0 => h ?_)
    exact BitVec.eq_of_toNat_eq (by simpa using h0)

theorem low_bit (a b : BitVec 8) (j : Nat) (hj : j < 8) :
    BitVec.extractLsb' j 1 (a ++ b) = BitVec.extractLsb' j 1 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have : i = 0 := by omega
  subst this
  simp [show j < 8 from hj]

/-- **Lane 0's pins on the RTL, serializer on or off.** With the identity output crossbar and the
    serializer not transmitting on lane 0, bits 0–3 of the RTL's `uo_out` are the spec chip's on
    every run-mode cycle. -/
theorem rtl_uo_lane0_bit (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (s : ChipState) (m : ModState) (hR : Rel s m) (hosel : s.outSel64 = identitySel64)
    (hsp : ethSparesLane0 m) (t j : Nat) (hj : j < 4) :
    BitVec.extractLsb' j 1 ((rtlOut ins m t).bvs 8 "uo_out") =
      BitVec.extractLsb' j 1 (chipOutputs (chipRun ins s t) false).uoOut := by
  let S : ChipStateEth := ⟨chipRun ins s t, (rtlRunN ins m t).regs.bvs 83 "eth_st"⟩
  have h := (chip_step_outputs (S := S) ⟨run_rel_N ins s m hR t, rfl⟩ (ins t).1 (ins t).2).1
  have hc : Sig.cfgMode (ins t).1 = false := by
    have := hrun t; unfold runMode at this; simp [Sig.cfgMode, this]
  rw [hc] at h
  rw [rtlOut, h]
  have hsel : S.chip.outSel64 = identitySel64 := by
    show (chipRun ins s t).outSel64 = _
    rw [(chipRun_cfg ins hrun s t).2.2.2, hosel]
  have hfree : Plumb.Proofs.EthTx.ethFree S.eth (Plumb.Proofs.LaneIsolation.selEntry S.chip.outSel64 j) := by
    rw [hsel]
    exact Plumb.Proofs.EthTx.free_of_cfg (run_eth_cfg ins hrun s m hR t) (free_lane0 _ hsp j hj)
  have q := (Plumb.Proofs.EthTx.pin_eth S j (by omega)).1
  rw [Plumb.Proofs.EthTx.not_owns_of_free hfree] at q
  simp only [Bool.false_eq_true, ↓reduceIte, Plumb.Proofs.EthTx.pinsOutEth, Plumb.Proofs.LaneIsolation.pinsOut] at q
  rw [low_bit _ _ j (by omega), low_bit _ _ j (by omega)] at q
  exact q

/-- **UART TX from firmware to the RTL's pin.** Take any RTL state related to a spec state in
    which `uart_tx` (the shipped program) is loaded in lane 0 at its loop head with the reset
    crossbars, and byte `b` is at the head of FIFO 0. If the chip stays in run mode, then on every
    cycle `t ≤ 85` bit 0 of the `PlumbCore` design's `uo_out` port is `uartTxWave b t`: START,
    the eight bits of `b` LSB first at 8 cycles per bit, STOP. Whatever the other lanes and pins
    do. -/
theorem rtl_uartTx_frame (b : BitVec 8) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (s : ChipState) (m : ModState) (hR : Rel s m)
    (hsp : ethSparesLane0 m) (hs : chipUartTxReady s) (hhead : rxFifoHead s.fifo0 = b) (hvld : rxFifoValid s.fifo0 = 1#1) :
    ∀ t, t ≤ 85 → BitVec.extractLsb' 0 1 ((rtlOut ins m t).bvs 8 "uo_out") = uartTxWave b t := by
  intro t ht
  rw [rtl_uo_lane0_bit ins hrun s m hR hs.2.2.1 hsp t 0 (by decide)]
  exact (chip_uartTx_frame b ins hrun s hs hhead hvld).1 t ht

/-- The RTL's lane 0 register after `t` cycles holds the spec chip's lane 0 state. -/
theorem rtl_lane0_eq (ins : Nat → BitVec 8 × BitVec 8) (s : ChipState) (m : ModState)
    (hR : Rel s m) (t : Nat) :
    (rtlRunN ins m t).regs.bvs 72 "lane0_st" = packLane (chipRun ins s t).lane0 :=
  (run_rel_N ins s m hR t).lane0

/-- **SPI master from firmware to the RTL's pins.** With the shipped `spi_master` loaded in lane 0
    at its loop head, both crossbars at reset and byte `b` at the head of FIFO 0, and the slave
    presenting `m` on `ui_in[0]` at the sampling cycles: for every cycle `t ≤ 48`, the `PlumbCore`
    design's `uo_out[2]` is CS_n, `uo_out[1]` is SCLK and (while data is shifted) `uo_out[0]` is
    MOSI carrying `b`; and on cycle 47 lane 0's register publishes `m` to the host. -/
theorem rtl_spiMaster_frame (b mi : BitVec 8) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (s : ChipState) (m : ModState) (hR : Rel s m)
    (hsp : ethSparesLane0 m) (hrom : imem0Holds s (romOf spiMaster)) (hen : lane0On s)
    (hisel : s.inSel64 = identitySel64) (hosel : s.outSel64 = identitySel64)
    (hs : spiReady s.lane0)
    (hhead : rxFifoHead s.fifo0 = b) (hvld : rxFifoValid s.fifo0 = 1#1)
    (hmiso : ∀ k, k < 8 →
      BitVec.extractLsb' 0 1 (ins (7 + 5 * k)).1 = BitVec.extractLsb' (7 - k) 1 mi) :
    (∀ t, t ≤ 48 →
      BitVec.extractLsb' 2 1 ((rtlOut ins m t).bvs 8 "uo_out") = spiCsWave t ∧
      BitVec.extractLsb' 1 1 ((rtlOut ins m t).bvs 8 "uo_out") = spiSclkWave t ∧
      (6 ≤ t → t < 46 →
        BitVec.extractLsb' 0 1 ((rtlOut ins m t).bvs 8 "uo_out") = spiMosiWave b t)) ∧
    (∃ L, (rtlRunN ins m 47).regs.bvs 72 "lane0_st" = packLane L ∧
      L.hostTx = mi ∧ L.hostTxVld = 1#1) := by
  have h := chip_spiMaster_frame b mi ins hrun s hrom hen hisel hosel hs hhead hvld hmiso
  refine ⟨fun t ht => ?_, ⟨_, rtl_lane0_eq ins s m hR 47, h.2.1, h.2.2.1⟩⟩
  rw [rtl_uo_lane0_bit ins hrun s m hR hosel hsp t 2 (by decide),
    rtl_uo_lane0_bit ins hrun s m hR hosel hsp t 1 (by decide),
    rtl_uo_lane0_bit ins hrun s m hR hosel hsp t 0 (by decide)]
  exact h.1 t ht

/-- **WS2812B from firmware to the RTL's pin.** With the shipped `ws2812_tx` loaded in lane 0 at
    its loop head, the reset output crossbar and the frame's bytes `bs` at the head of FIFO 0 on
    the cycles `wsByteAt i` (FIFO empty on `wsByteAt bs.length`), the `PlumbCore` design's
    `uo_out[0]` is low for cycles 0–3, then carries the 62-cycle bit cells of every byte, MSB
    first, back to back, then stays low for the latch time (15,044 cycles after the last cell). -/
theorem rtl_ws2812Tx_frame (bs : List (BitVec 8)) (hne : 0 < bs.length)
    (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (s : ChipState) (m : ModState) (hR : Rel s m)
    (hsp : ethSparesLane0 m) (hrom : imem0Holds s (romOf ws2812Tx)) (hen : lane0On s)
    (hosel : s.outSel64 = identitySel64) (hs : wsReady s.lane0)
    (hin : ∀ i (hi : i < bs.length),
      rxFifoHead (chipRun ins s (wsByteAt i)).fifo0 = bs[i] ∧
      rxFifoValid (chipRun ins s (wsByteAt i)).fifo0 = 1#1)
    (hend : rxFifoValid (chipRun ins s (wsByteAt bs.length)).fifo0 = 0#1) :
    (∀ t, t ≤ 3 → BitVec.extractLsb' 0 1 ((rtlOut ins m t).bvs 8 "uo_out") = 0#1) ∧
    (∀ i (hi : i < bs.length), ∀ k, k < 8 → ∀ j, j ≤ 62 →
      BitVec.extractLsb' 0 1 ((rtlOut ins m (3 + 496 * i + 62 * k + j)).bvs 8 "uo_out") =
        wsWave (BitVec.extractLsb' (7 - k) 1 bs[i]) j) ∧
    (∀ t, 3 + 496 * bs.length ≤ t → t ≤ 3 + 496 * bs.length + 15044 →
      BitVec.extractLsb' 0 1 ((rtlOut ins m t).bvs 8 "uo_out") = 0#1) := by
  have h := chip_ws2812Tx_frame bs hne ins hrun s hrom hen hosel hs hin hend
  refine ⟨fun t ht => ?_, fun i hi k hk j hj => ?_, fun t h1 h2 => ?_⟩
  · rw [rtl_uo_lane0_bit ins hrun s m hR hosel hsp t 0 (by decide)]; exact h.1 t ht
  · rw [rtl_uo_lane0_bit ins hrun s m hR hosel hsp _ 0 (by decide)]; exact h.2.1 i hi k hk j hj
  · rw [rtl_uo_lane0_bit ins hrun s m hR hosel hsp t 0 (by decide)]; exact h.2.2.1 t h1 h2

/-- **UART RX from the RTL's pin to the host.** With the shipped `uart_rx` loaded in lane 0 at its
    loop head and the reset input crossbar, if `ui_in[0]` carries a START bit, the eight bits of
    `b` at the sampling cycles and is high on cycles 72 and 73 (the start of STOP), then on
    cycle 70 the `PlumbCore` design's lane 0 register publishes `b` to the host with its valid
    bit set. -/
theorem rtl_uartRx_frame (b : BitVec 8) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (s : ChipState) (m : ModState) (hR : Rel s m)
    (hrom : imem0Holds s (romOf uartRx)) (hen : lane0On s) (hsel : s.inSel64 = identitySel64)
    (hs : uartRxReady s.lane0)
    (hstart : BitVec.extractLsb' 0 1 (ins 0).1 = 0#1)
    (hbits : ∀ k, k < 8 → BitVec.extractLsb' 0 1 (ins (12 + 8 * k)).1 = BitVec.extractLsb' k 1 b)
    (hstop0 : BitVec.extractLsb' 0 1 (ins 72).1 = 1#1)
    (hstop1 : BitVec.extractLsb' 0 1 (ins 73).1 = 1#1) :
    ∃ L, (rtlRunN ins m 70).regs.bvs 72 "lane0_st" = packLane L ∧
      L.hostTx = b ∧ L.hostTxVld = 1#1 := by
  have h := chip_uartRx_frame b ins hrun s hrom hen hsel hs hstart hbits hstop0 hstop1
  exact ⟨_, rtl_lane0_eq ins s m hR 70, h.1,
    ((h.2.1 70 (by omega) (by split <;> omega)).1).trans (by simp)⟩

end Plumb.Proofs.RtlFirmware
