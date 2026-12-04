import Std.Tactic.BVDecide
import Plumb.Spec.System
import Plumb.Firmware.Run
import Plumb.Proofs.CrossbarProofs
import Plumb.Proofs.ShippedFirmware

/-!
# Shipped firmware on the whole chip (`Plumb.Proofs.ChipFirmware`)

`Plumb.Proofs.ShippedFirmware` proves the shipped programs on one lane of the ISA model, against
arbitrary inputs (`runF`). This file lifts those theorems to the whole-chip model `stepChip`, and
states the results about the chip's output pins, `chipOutputs`.

The bridge is `chip_lane0_eq_runF`: while the chip stays in run mode (`ui_in[7] = 0`), lane 0
is enabled and instruction memory 0 holds a program `rom`, lane 0 of the chip trace is exactly
`runF rom` run against the inputs the chip actually feeds it on each cycle (`lane0In`: the
input crossbar, the event crossbar, the head of FIFO 0 and the shared codec's response). The
firmware theorems constrain those inputs only on the cycles where the program reads them, so
each one turns into a chip-level hypothesis about the chip state at that cycle.

Results are stated for `chipRun`, which feeds `stepChip` one `(ui_in, uio_in)` pair per cycle
with `rst_n = 1`, and are about `chipOutputs (chipRun ins st t) false`. Composing them with a
theorem that the RTL design tracks `stepChip` (and that its outputs are `chipOutputs`) gives the
same statements about the RTL's pins.
-/

namespace Plumb.Proofs

open Plumb.Spec Plumb.Firmware

/-- The whole chip run for `n` cycles with `rst_n = 1`; cycle `k` sees `ins k = (ui_in, uio_in)`. -/
noncomputable def chipRun : (Nat → BitVec 8 × BitVec 8) → ChipState → Nat → ChipState
  | _, st, 0 => st
  | ins, st, n + 1 => chipRun (fun k => ins (k + 1)) (stepChip st true (ins 0).1 (ins 0).2) n

theorem chipRun_zero (ins : Nat → BitVec 8 × BitVec 8) (st : ChipState) : chipRun ins st 0 = st := rfl

theorem chipRun_succ (ins : Nat → BitVec 8 × BitVec 8) (st : ChipState) (n : Nat) :
    chipRun ins st (n + 1) = chipRun (fun k => ins (k + 1)) (stepChip st true (ins 0).1 (ins 0).2) n :=
  rfl

/-- What lane 0 reads on a run-mode cycle of the chip: input pins through the input crossbar,
    the event bus, the head and valid bit of FIFO 0, and the codec response produced by the
    arbiter (lane 0 > 1 > 2 > 3). These are the same expressions `stepChip` uses. -/
noncomputable def lane0In (st : ChipState) (uiIn uioIn : BitVec 8) : LaneIn :=
  let physIn : BitVec 16 := uioIn ++ uiIn
  let routedIn := route16Fast physIn st.inSel64
  let evtBus := eventXbar st.lane0.evtOut st.lane1.evtOut st.lane2.evtOut st.lane3.evtOut
  let en0 := BitVec.extractLsb' 0 1 st.laneEn == 1#1
  let en1 := BitVec.extractLsb' 1 1 st.laneEn == 1#1
  let en2 := BitVec.extractLsb' 2 1 st.laneEn == 1#1
  let en3 := BitVec.extractLsb' 3 1 st.laneEn == 1#1
  let inst0 := readIMem st.imem0 st.lane0.pc
  let inst1 := readIMem st.imem1 st.lane1.pc
  let inst2 := readIMem st.imem2 st.lane2.pc
  let inst3 := readIMem st.imem3 st.lane3.pc
  let (v0, c0, d0, b0) := laneCodecReq en0 st.lane0 inst0
  let (v1, c1, d1, b1) := laneCodecReq en1 st.lane1 inst1
  let (v2, c2, d2, b2) := laneCodecReq en2 st.lane2 inst2
  let (v3, c3, d3, b3) := laneCodecReq en3 st.lane3 inst3
  let codecValid := v0 || v1 || v2 || v3
  let codecCmd   := if v0 then c0 else if v1 then c1 else if v2 then c2 else c3
  let codecData  := if v0 then d0 else if v1 then d1 else if v2 then d2 else d3
  let codecBit   := if v0 then b0 else if v1 then b1 else if v2 then b2 else b3
  { inPin     := BitVec.extractLsb' 0 4 routedIn
    evtIn     := evtBus
    hostRx    := rxFifoHead st.fifo0
    hostRxVld := rxFifoValid st.fifo0
    cresp     := (stepCodec codecValid st.codec codecCmd codecData codecBit).2 }

/-- Run mode: `ui_in[7] = 0`. -/
def runMode (uiIn : BitVec 8) : Prop := BitVec.extractLsb' 7 1 uiIn = 0#1

private theorem cfg_false {uiIn : BitVec 8} (h : runMode uiIn) :
    (BitVec.extractLsb' 7 1 uiIn == 1#1) = false := by
  unfold runMode at h; rw [h]; decide

/-- One run-mode cycle: lane 0 takes one `stepLane` step on the instruction its memory holds,
    against `lane0In`. -/
theorem stepChip_lane0 (st : ChipState) (uiIn uioIn : BitVec 8) (h : runMode uiIn) :
    (stepChip st true uiIn uioIn).lane0 =
      stepLane (BitVec.extractLsb' 0 1 st.laneEn == 1#1) st.lane0
        (readIMem st.imem0 st.lane0.pc) (lane0In st uiIn uioIn).inPin (lane0In st uiIn uioIn).evtIn
        (lane0In st uiIn uioIn).hostRx (lane0In st uiIn uioIn).hostRxVld
        (lane0In st uiIn uioIn).cresp := by
  simp only [stepChip, cfg_false h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, lane0In]

/-- Run mode leaves the configuration alone: instruction memory 0, lane enables and both
    crossbars. -/
theorem stepChip_run_cfg (st : ChipState) (uiIn uioIn : BitVec 8) (h : runMode uiIn) :
    (stepChip st true uiIn uioIn).imem0 = st.imem0 ∧
    (stepChip st true uiIn uioIn).laneEn = st.laneEn ∧
    (stepChip st true uiIn uioIn).inSel64 = st.inSel64 ∧
    (stepChip st true uiIn uioIn).outSel64 = st.outSel64 := by
  simp only [stepChip, cfg_false h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl

/-- The configuration is constant along a run-mode trace. -/
theorem chipRun_cfg (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (st : ChipState) (n : Nat) :
    (chipRun ins st n).imem0 = st.imem0 ∧ (chipRun ins st n).laneEn = st.laneEn ∧
    (chipRun ins st n).inSel64 = st.inSel64 ∧ (chipRun ins st n).outSel64 = st.outSel64 := by
  induction n generalizing ins st with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    rw [chipRun_succ]
    obtain ⟨a, b, c, d⟩ := ih (fun k => ins (k + 1)) (fun k => hrun (k + 1))
      (stepChip st true (ins 0).1 (ins 0).2)
    obtain ⟨a', b', c', d'⟩ := stepChip_run_cfg st (ins 0).1 (ins 0).2 (hrun 0)
    exact ⟨a.trans a', b.trans b', c.trans c', d.trans d'⟩

/-- Instruction memory 0 holds `rom`. -/
def imem0Holds (st : ChipState) (rom : BitVec 6 → BitVec 16) : Prop :=
  ∀ pc, readIMem st.imem0 pc = rom pc

/-- Lane 0 is enabled. -/
def lane0On (st : ChipState) : Prop := BitVec.extractLsb' 0 1 st.laneEn = 1#1

/-- **Simulation: chip lane 0 is the single-lane runner.** While the chip is in run mode, lane 0
    is enabled and instruction memory 0 holds `rom`, lane 0 of the chip after `n` cycles is
    `runF rom` run for `n` cycles against the inputs the chip feeds it, cycle by cycle. Other
    lanes may run anything. -/
theorem chip_lane0_eq_runF (rom : BitVec 6 → BitVec 16) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState) (hen : lane0On st) (hrom : imem0Holds st rom)
    (n : Nat) :
    (chipRun ins st n).lane0 =
      runF rom (fun k => lane0In (chipRun ins st k) (ins k).1 (ins k).2) st.lane0 n := by
  induction n generalizing ins st with
  | zero => rfl
  | succ n ih =>
    obtain ⟨himem, hlen, -, -⟩ := stepChip_run_cfg st (ins 0).1 (ins 0).2 (hrun 0)
    have hen' : lane0On (stepChip st true (ins 0).1 (ins 0).2) := by
      unfold lane0On; rw [hlen]; exact hen
    have hrom' : imem0Holds (stepChip st true (ins 0).1 (ins 0).2) rom := by
      intro pc; rw [himem]; exact hrom pc
    rw [chipRun_succ, ih (fun k => ins (k + 1)) (fun k => hrun (k + 1)) _ hen' hrom', runF_succ]
    have hstep : (stepChip st true (ins 0).1 (ins 0).2).lane0 =
        stepIn rom st.lane0 (lane0In (chipRun ins st 0) (ins 0).1 (ins 0).2) := by
      rw [stepChip_lane0 st _ _ (hrun 0), chipRun_zero, stepIn, hrom]
      unfold lane0On at hen
      rw [hen]; rfl
    rw [hstep]
    rfl

/-- With the reset (identity) output crossbar, `uo_out[i]` for `i < 4` is lane 0's output pin `i`
    (outside configuration mode). -/
theorem chipOutputs_uo_lane0 (st : ChipState) (hsel : st.outSel64 = identitySel64) (i : Nat)
    (hi : i < 4) :
    BitVec.extractLsb' i 1 (chipOutputs st false).uoOut = pinOut st.lane0 i := by
  simp only [chipOutputs, route16Fast, hsel, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
    pinOut]
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals plumb_bv_bits

/-- With the reset (identity) input crossbar, lane 0's input pin `i` (for `i < 4`) is `ui_in[i]`. -/
theorem lane0In_pin (st : ChipState) (uiIn uioIn : BitVec 8) (hsel : st.inSel64 = identitySel64)
    (i : Nat) (hi : i < 4) :
    pinIn (lane0In st uiIn uioIn) i = BitVec.extractLsb' i 1 uiIn := by
  simp only [lane0In, route16Fast, hsel, beq_self_eq_true, ↓reduceIte, pinIn]
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals plumb_bv_bits

-- ============================================================================
-- UART TX on the chip
-- ============================================================================

/-- The chip is ready to send a UART frame: run mode configuration with `uart_tx` in
    instruction memory 0, lane 0 enabled at its loop head, and the reset (identity) crossbars. -/
def chipUartTxReady (st : ChipState) : Prop :=
  imem0Holds st (romOf uartTx) ∧ lane0On st ∧ st.outSel64 = identitySel64 ∧
  uartTxReady st.lane0

/-- **UART TX, one frame, on the chip's output pin.** The chip is in run mode for 85 cycles with
    `uart_tx` loaded in lane 0 at its loop head and the reset crossbars, and byte `b` is at the head
    of FIFO 0 (pushed earlier by the host's `0x5` command). Then on every cycle `t ≤ 85` the
    chip's output pin `uo_out[0]` equals `uartTxWave b t` (START, `b` LSB first at 8 cycles per bit,
    STOP), whatever the other lanes, pins and host stream do, and the chip is ready for the next
    frame at `t = 85`. -/
theorem chip_uartTx_frame (b : BitVec 8) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState) (hs : chipUartTxReady st)
    (hhead : rxFifoHead st.fifo0 = b) (hvld : rxFifoValid st.fifo0 = 1#1) :
    (∀ t, t ≤ 85 →
      BitVec.extractLsb' 0 1 (chipOutputs (chipRun ins st t) false).uoOut = uartTxWave b t) ∧
    chipUartTxReady (chipRun ins st 85) := by
  obtain ⟨hrom, hen, hsel, hready⟩ := hs
  have hsim := chip_lane0_eq_runF (romOf uartTx) ins hrun st hen hrom
  have hf := uartTx_frame b (fun k => lane0In (chipRun ins st k) (ins k).1 (ins k).2) st.lane0
    hready (by simpa [lane0In, chipRun_zero] using hhead)
    (by simpa [lane0In, chipRun_zero] using hvld)
  have hc := chipRun_cfg ins hrun st
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [chipOutputs_uo_lane0 _ ((hc t).2.2.2.trans hsel) 0 (by omega), hsim t]
    exact (hf.1 t ht).1
  · refine ⟨?_, ?_, (hc 85).2.2.2.trans hsel, ?_⟩
    · intro pc; rw [(hc 85).1]; exact hrom pc
    · unfold lane0On; rw [(hc 85).2.1]; exact hen
    · rw [hsim 85]; exact hf.2

/-- **UART TX, a stream of bytes, on the chip's output pin.** If byte `i` of `bs` is at the head of
    FIFO 0 at cycle `85 i`, `uo_out[0]` carries frame `i` on cycles `85 i .. 85 i + 85`, for every `i`. -/
theorem chip_uartTx_frames (bs : List (BitVec 8)) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState) (hs : chipUartTxReady st)
    (hin : ∀ i (h : i < bs.length),
      rxFifoHead (chipRun ins st (85 * i)).fifo0 = bs[i] ∧
      rxFifoValid (chipRun ins st (85 * i)).fifo0 = 1#1) :
    ∀ i (h : i < bs.length), ∀ t, t ≤ 85 →
      BitVec.extractLsb' 0 1 (chipOutputs (chipRun ins st (85 * i + t)) false).uoOut =
        uartTxWave bs[i] t := by
  obtain ⟨hrom, hen, hsel, hready⟩ := hs
  have hc := chipRun_cfg ins hrun st
  have hsim := chip_lane0_eq_runF (romOf uartTx) ins hrun st hen hrom
  have hf := uartTx_frames bs (fun k => lane0In (chipRun ins st k) (ins k).1 (ins k).2) st.lane0
    hready (fun i h => by
      obtain ⟨a, c⟩ := hin i h
      exact ⟨by simpa [lane0In] using a, by simpa [lane0In] using c⟩)
  intro i hi t ht
  rw [chipOutputs_uo_lane0 _ ((hc _).2.2.2.trans hsel) 0 (by omega), hsim]
  exact hf i hi t ht

/-- The inputs lane 0 sees along the chip trace. -/
noncomputable def chipLane0In (ins : Nat → BitVec 8 × BitVec 8) (st : ChipState) : Nat → LaneIn :=
  fun k => lane0In (chipRun ins st k) (ins k).1 (ins k).2

/-- `uo_out[i]` (`i < 4`) along the chip trace is output pin `i` of the single-lane run. -/
theorem chip_uo_eq_runF (rom : BitVec 6 → BitVec 16) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState) (hen : lane0On st) (hrom : imem0Holds st rom)
    (hsel : st.outSel64 = identitySel64) (t i : Nat) (hi : i < 4) :
    BitVec.extractLsb' i 1 (chipOutputs (chipRun ins st t) false).uoOut =
      pinOut (runF rom (chipLane0In ins st) st.lane0 t) i := by
  rw [chipOutputs_uo_lane0 _ ((chipRun_cfg ins hrun st t).2.2.2.trans hsel) i hi,
    chip_lane0_eq_runF rom ins hrun st hen hrom t]
  rfl

/-- Along the chip trace with the identity input crossbar, lane 0's input pin `i` on cycle `k`
    is `ui_in[i]` on cycle `k`. -/
theorem chipLane0In_pin (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (st : ChipState) (hsel : st.inSel64 = identitySel64) (k i : Nat) (hi : i < 4) :
    pinIn (chipLane0In ins st k) i = BitVec.extractLsb' i 1 (ins k).1 :=
  lane0In_pin _ _ _ ((chipRun_cfg ins hrun st k).2.2.1.trans hsel) i hi

/-- With streaming off, a run-mode cycle never pushes into FIFO 0: it only pops, and only on
    a cycle where lane 0 is enabled, not delaying, and issues `HOST_RX` (the instruction whose
    `hostRx` read the lane takes). Streaming stays off. -/
theorem stepChip_fifo0_run (st : ChipState) (uiIn uioIn : BitVec 8) (h : runMode uiIn)
    (hse : st.streamEn = false) :
    (stepChip st true uiIn uioIn).streamEn = false ∧
    ∃ d, (stepChip st true uiIn uioIn).fifo0 =
      stepRxFifo st.fifo0 false d
        ((BitVec.extractLsb' 0 1 st.laneEn == 1#1) && (st.lane0.delay == 0#8) &&
         (BitVec.extractLsb' 12 4 (readIMem st.imem0 st.lane0.pc) == Op.HOST_IO) &&
         (BitVec.extractLsb' 8 2 (readIMem st.imem0 st.lane0.pc) == 1#2)) := by
  simp only [stepChip, cfg_false h, hse, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or, Bool.false_and]
  exact ⟨by first | trivial | rfl, _, rfl⟩

/-- **UART TX on the chip consumes its byte.** At the start of a frame (`chipUartTxReady`), with
    streaming off, the chip pops FIFO 0 on cycle 0, the same cycle lane 0's `HOST_RX` reads the
    head. So a FIFO holding exactly the byte `b` is empty after that cycle. -/
theorem chip_uartTx_pop (st : ChipState) (uiIn uioIn : BitVec 8) (h : runMode uiIn)
    (hs : chipUartTxReady st) (hse : st.streamEn = false) :
    ∃ d, (stepChip st true uiIn uioIn).fifo0 = stepRxFifo st.fifo0 false d true := by
  obtain ⟨hrom, hen, -, hpc, hd, -, -⟩ := hs
  obtain ⟨-, d, hf⟩ := stepChip_fifo0_run st uiIn uioIn h hse
  refine ⟨d, ?_⟩
  rw [hf, hrom, hpc, hd]
  unfold lane0On at hen
  rw [hen]
  simp only [romOf, uartTx_words, Op.HOST_IO, BitVec.reduceToNat, List.getD_cons_succ,
    List.getD_cons_zero, BitVec.reduceExtractLsb', BitVec.reduceBEq, Bool.and_self]

-- ============================================================================
-- UART RX on the chip
-- ============================================================================

/-- **UART RX, one frame, from the chip's input pin.** `uart_rx` in lane 0 at its loop head,
    identity input crossbar, run mode. If `ui_in[0]` falls on cycle 0 (START), reads `b` LSB
    first at the bit centres `12 + 8k`, and is high on cycles 72 and 73 (start of STOP), then
    lane 0 publishes `b` to its host TX port with the strobe high on cycle 70 and only then,
    pulses event 1 on cycle 71 and only then, and is back at its loop head on cycle 73 (74 if
    `ui_in[0]` is still low on cycle 71). -/
theorem chip_uartRx_frame (b : BitVec 8) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState)
    (hrom : imem0Holds st (romOf uartRx)) (hen : lane0On st) (hsel : st.inSel64 = identitySel64)
    (hs : uartRxReady st.lane0)
    (hstart : BitVec.extractLsb' 0 1 (ins 0).1 = 0#1)
    (hbits : ∀ k, k < 8 → BitVec.extractLsb' 0 1 (ins (12 + 8 * k)).1 = BitVec.extractLsb' k 1 b)
    (hstop0 : BitVec.extractLsb' 0 1 (ins 72).1 = 1#1)
    (hstop1 : BitVec.extractLsb' 0 1 (ins 73).1 = 1#1) :
    (chipRun ins st 70).lane0.hostTx = b ∧
    (∀ t, 1 ≤ t → t ≤ (if BitVec.extractLsb' 0 1 (ins 71).1 = 1#1 then 73 else 74) →
      (chipRun ins st t).lane0.hostTxVld = (if t = 70 then 1#1 else 0#1) ∧
      (chipRun ins st t).lane0.evtOut = (if t = 71 then 1#4 else 0#4)) ∧
    uartRxReady
      (chipRun ins st (if BitVec.extractLsb' 0 1 (ins 71).1 = 1#1 then 73 else 74)).lane0 := by
  have hsim := chip_lane0_eq_runF (romOf uartRx) ins hrun st hen hrom
  have hpin := chipLane0In_pin ins hrun st hsel
  have hf := uartRx_frame b (chipLane0In ins st) st.lane0 hs
    ((hpin 0 0 (by omega)).trans hstart)
    (fun k hk => (hpin _ 0 (by omega)).trans (hbits k hk))
    ((hpin 72 0 (by omega)).trans hstop0) ((hpin 73 0 (by omega)).trans hstop1)
  have hend : uartRxEnd (chipLane0In ins st) =
      (if BitVec.extractLsb' 0 1 (ins 71).1 = 1#1 then 73 else 74) := by
    unfold uartRxEnd; rw [hpin 71 0 (by omega)]
  rw [hend] at hf
  refine ⟨?_, fun t h1 ht => ?_, ?_⟩
  · rw [hsim]; exact hf.1
  · rw [hsim]; exact hf.2.1 t h1 ht
  · rw [hsim]; exact hf.2.2

-- ============================================================================
-- SPI master on the chip
-- ============================================================================

/-- **SPI master (mode 0), one transfer, on the chip's pins.** `spi_master` in lane 0 at its loop
    head, identity crossbars, run mode, byte `b` at the head of FIFO 0. For 48 cycles
    `uo_out[2]` (CS_n) follows `spiCsWave`, `uo_out[1]` (SCLK) follows `spiSclkWave`, and
    `uo_out[0]` (MOSI) follows `spiMosiWave b` while CS_n is low. If `ui_in[0]` (MISO) reads `m`
    MSB first on the cycles `7 + 5k` (SCLK high), lane 0 publishes `m` to the host on cycle 47.
    Back at the loop head on cycle 48. -/
theorem chip_spiMaster_frame (b m : BitVec 8) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState)
    (hrom : imem0Holds st (romOf spiMaster)) (hen : lane0On st)
    (hisel : st.inSel64 = identitySel64) (hosel : st.outSel64 = identitySel64)
    (hs : spiReady st.lane0)
    (hhead : rxFifoHead st.fifo0 = b) (hvld : rxFifoValid st.fifo0 = 1#1)
    (hmiso : ∀ k, k < 8 →
      BitVec.extractLsb' 0 1 (ins (7 + 5 * k)).1 = BitVec.extractLsb' (7 - k) 1 m) :
    (∀ t, t ≤ 48 →
      BitVec.extractLsb' 2 1 (chipOutputs (chipRun ins st t) false).uoOut = spiCsWave t ∧
      BitVec.extractLsb' 1 1 (chipOutputs (chipRun ins st t) false).uoOut = spiSclkWave t ∧
      (6 ≤ t → t < 46 →
        BitVec.extractLsb' 0 1 (chipOutputs (chipRun ins st t) false).uoOut = spiMosiWave b t)) ∧
    (chipRun ins st 47).lane0.hostTx = m ∧ (chipRun ins st 47).lane0.hostTxVld = 1#1 ∧
    spiReady (chipRun ins st 48).lane0 := by
  have hsim := chip_lane0_eq_runF (romOf spiMaster) ins hrun st hen hrom
  have huo := chip_uo_eq_runF (romOf spiMaster) ins hrun st hen hrom hosel
  have hpin := chipLane0In_pin ins hrun st hisel
  have hf := spiMaster_frame b m (chipLane0In ins st) st.lane0 hs
    (by simpa [chipLane0In, lane0In, chipRun_zero] using hhead)
    (by simpa [chipLane0In, lane0In, chipRun_zero] using hvld)
    (fun k hk => (hpin _ 0 (by omega)).trans (hmiso k hk))
  refine ⟨fun t ht => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, c, d, -⟩ := hf.1 t ht
    rw [huo t 2 (by omega), huo t 1 (by omega), huo t 0 (by omega)]
    exact ⟨a, c, d⟩
  · rw [hsim]; exact hf.2.1
  · rw [hsim]; exact hf.2.2.1
  · rw [hsim]; exact hf.2.2.2

-- ============================================================================
-- WS2812 on the chip
-- ============================================================================

/-- **WS2812B transmitter, one frame, on the chip's output pin.** `ws2812_tx` in lane 0 at its
    loop head, identity output crossbar, run mode, and the frame's bytes `bs` at the head of
    FIFO 0 on the cycles `wsByteAt i` where the program takes them (the host streams them in),
    FIFO 0 empty on `wsByteAt bs.length`. `uo_out[0]` is low for 3 cycles, then carries byte `i`,
    bit `7 - k` in the 62-cycle cell starting at `3 + 496 i + 62 k` (`wsWave`: high 20 cycles for
    a 0, 40 for a 1), then stays low for the latch time, and lane 0 is back at its loop head. -/
theorem chip_ws2812Tx_frame (bs : List (BitVec 8)) (hne : 0 < bs.length)
    (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1) (st : ChipState)
    (hrom : imem0Holds st (romOf ws2812Tx)) (hen : lane0On st)
    (hosel : st.outSel64 = identitySel64) (hs : wsReady st.lane0)
    (hin : ∀ i (hi : i < bs.length),
      rxFifoHead (chipRun ins st (wsByteAt i)).fifo0 = bs[i] ∧
      rxFifoValid (chipRun ins st (wsByteAt i)).fifo0 = 1#1)
    (hend : rxFifoValid (chipRun ins st (wsByteAt bs.length)).fifo0 = 0#1) :
    (∀ t, t ≤ 3 → BitVec.extractLsb' 0 1 (chipOutputs (chipRun ins st t) false).uoOut = 0#1) ∧
    (∀ i (hi : i < bs.length), ∀ k, k < 8 → ∀ j, j ≤ 62 →
      BitVec.extractLsb' 0 1 (chipOutputs (chipRun ins st (3 + 496 * i + 62 * k + j)) false).uoOut =
        wsWave (BitVec.extractLsb' (7 - k) 1 bs[i]) j) ∧
    (∀ t, 3 + 496 * bs.length ≤ t → t ≤ 3 + 496 * bs.length + 15044 →
      BitVec.extractLsb' 0 1 (chipOutputs (chipRun ins st t) false).uoOut = 0#1) ∧
    wsReady (chipRun ins st (3 + 496 * bs.length + 15044)).lane0 := by
  have hsim := chip_lane0_eq_runF (romOf ws2812Tx) ins hrun st hen hrom
  have huo := chip_uo_eq_runF (romOf ws2812Tx) ins hrun st hen hrom hosel
  have hf := ws2812Tx_frame bs hne (chipLane0In ins st) st.lane0 hs
    (fun i hi => by
      obtain ⟨a, c⟩ := hin i hi
      exact ⟨by simpa [chipLane0In, lane0In] using a, by simpa [chipLane0In, lane0In] using c⟩)
    (by simpa [chipLane0In, lane0In] using hend)
  refine ⟨fun t ht => ?_, fun i hi k hk j hj => ?_, fun t h1 h2 => ?_, ?_⟩
  · rw [huo t 0 (by omega)]; exact (hf.1 t ht).1
  · rw [huo _ 0 (by omega)]; exact (hf.2.1 i hi k hk j hj).1
  · rw [huo t 0 (by omega)]; exact (hf.2.2.1 t h1 h2).1
  · rw [hsim]; exact hf.2.2.2

end Plumb.Proofs
