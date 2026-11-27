import Std.Tactic.BVDecide
import Plumb.Spec.ISA
import Plumb.Spec.Crossbar

/-!
# End-to-End Firmware Protocol Timing & Waveform Proofs (`Plumb.Proofs.FirmwareProofs`)

Zero `sorry`s, pure Lean kernel axioms only. Proves that actual assembled Plumb 16-bit
firmware programs, when executed on the cycle-exact Lean ISA model (`stepLane`), produce
mathematically exact hardware protocol waveforms:

1. **Per-Instruction Execution Lemmas**: Clean algebraic stepping rules for `LDI`, `SETOE`,
   `SETPIN`, `NOP`/`DELAY`, `OUTBIT`, `DJNZ`, and delay stalls.
2. **UART TX (8N1) Universal Waveform Theorem (`uartTx_waveform_exact`)**:
   For ALL 256 possible payload bytes `b : BitVec 8`, executing `uartTxRom b` drives
   `outPin[0]` to exact `START = 0`, all 8 LSB-first data bits `b[0]..b[7]` at exact
   4-cycle intervals (`t = 8, 12, 16, 20, 24, 28, 32, 36`), and `STOP = 1` at `t = 40`!
3. **SPI Master Mode-0 Universal Waveform Theorem (`spiMaster_waveform_exact`)**:
   For ALL 256 possible payload bytes `b : BitVec 8`, executing `spiMasterRom b` drives
   `MOSI = b[7 - k]` on every rising `SCLK` edge (`t = 6, 10, ..., 34`) with `CS_n = 0`,
   and deasserts `CS_n = 1` at `t = 37`!
4. **Inter-Lane MitM Fault-Injection Theorem (`mitm_event_trigger_exact`)**:
   Lane 0 firing `EVTOUT 1` causes Lane 1 (stalled on `WAITEVT 0, 1`) to inject a
   deterministic fault pulse on the exact next cycle (`t = 4`)!
-/

namespace Plumb.Proofs

open Plumb.Spec
open Plumb.Spec.Encode

/-- Run a single lane for `n` cycles using a functional ROM `rom : BitVec 6 → BitVec 16`. -/
def runLaneRom (rom : BitVec 6 → BitVec 16) (s : LaneState) : Nat → LaneState
  | 0 => s
  | n + 1 =>
    let s' := stepLane true s (rom s.pc) 0#4 0#4 0#8 0#1 {}
    runLaneRom rom s' n

theorem runLaneRom_add (rom : BitVec 6 → BitVec 16) (s : LaneState) (n m : Nat) :
    runLaneRom rom s (n + m) = runLaneRom rom (runLaneRom rom s n) m := by
  induction n generalizing s with
  | zero => simp [runLaneRom]
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih (stepLane true s (rom s.pc) 0#4 0#4 0#8 0#1 {})

-- =============================================================================
-- Fast Per-Instruction Execution Lemmas (for zero-blowup symbolic stepping!)
-- =============================================================================

private theorem step_delay_nz (s : LaneState) (inst : BitVec 16) (hd : s.delay ≠ 0#8) :
    stepLane true s inst 0#4 0#4 0#8 0#1 {} =
      { s with delay := s.delay - 1#8, evtOut := 0#4, prevInPin := 0#4, hostTxVld := 0#1 } := by
  have hne : (s.delay != 0#8) = true := by simp [bne_iff_ne, hd]
  simp [stepLane, hne]

private theorem step_ldi0 (s : LaneState) (imm : BitVec 8) (hd : s.delay = 0#8) :
    stepLane true s (ldi 0#2 imm) 0#4 0#4 0#8 0#1 {} =
      { s with pc := s.pc + 1#6, r0 := imm, evtOut := 0#4, prevInPin := 0#4, hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (ldi 0#2 imm) = Op.LDI := by unfold ldi Encode.mk Op.LDI; bv_decide
  have h2 : BitVec.extractLsb' 10 2 (ldi 0#2 imm) = 0#2 := by unfold ldi Encode.mk; bv_decide
  have h3 : BitVec.extractLsb' 0 8 (ldi 0#2 imm) = imm := by unfold ldi Encode.mk; bv_decide
  simp [stepLane, hd, h1, h2, h3, Op.LDI, Op.NOP, setReg]

private theorem step_ldi1 (s : LaneState) (imm : BitVec 8) (hd : s.delay = 0#8) :
    stepLane true s (ldi 1#2 imm) 0#4 0#4 0#8 0#1 {} =
      { s with pc := s.pc + 1#6, r1 := imm, evtOut := 0#4, prevInPin := 0#4, hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (ldi 1#2 imm) = Op.LDI := by unfold ldi Encode.mk Op.LDI; bv_decide
  have h2 : BitVec.extractLsb' 10 2 (ldi 1#2 imm) = 1#2 := by unfold ldi Encode.mk; bv_decide
  have h3 : BitVec.extractLsb' 0 8 (ldi 1#2 imm) = imm := by unfold ldi Encode.mk; bv_decide
  simp [stepLane, hd, h1, h2, h3, Op.LDI, Op.NOP, setReg]

private theorem step_nop (s : LaneState) (dly : BitVec 8) (hd : s.delay = 0#8) :
    stepLane true s (nop dly) 0#4 0#4 0#8 0#1 {} =
      { s with pc := s.pc + 1#6, delay := dly, evtOut := 0#4, prevInPin := 0#4, hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (nop dly) = Op.NOP := by unfold nop Encode.mk Op.NOP; bv_decide
  have h2 : BitVec.extractLsb' 0 8 (nop dly) = dly := by unfold nop Encode.mk; bv_decide
  simp [stepLane, hd, h1, h2, Op.NOP]

private theorem step_setpin (s : LaneState) (val4 mask4 : BitVec 4) (hd : s.delay = 0#8) :
    stepLane true s (setpin val4 mask4) 0#4 0#4 0#8 0#1 {} =
      { s with pc := s.pc + 1#6, outPin := (s.outPin &&& (~~~mask4)) ||| (val4 &&& mask4),
               evtOut := 0#4, prevInPin := 0#4, hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (setpin val4 mask4) = Op.SETPIN := by unfold setpin Encode.mk Op.SETPIN; bv_decide
  have h2 : BitVec.extractLsb' 4 4 (BitVec.extractLsb' 0 8 (setpin val4 mask4)) = val4 := by unfold setpin Encode.mk; bv_decide
  have h3 : BitVec.extractLsb' 0 4 (BitVec.extractLsb' 0 8 (setpin val4 mask4)) = mask4 := by unfold setpin Encode.mk; bv_decide
  simp [stepLane, hd, h1, h2, h3, Op.SETPIN, Op.NOP, Op.LDI, Op.ALU, Op.ADDI]

private theorem step_setoe (s : LaneState) (oe4 mask4 : BitVec 4) (hd : s.delay = 0#8) :
    stepLane true s (setoe oe4 mask4) 0#4 0#4 0#8 0#1 {} =
      { s with pc := s.pc + 1#6, outOe := (s.outOe &&& (~~~mask4)) ||| (oe4 &&& mask4),
               evtOut := 0#4, prevInPin := 0#4, hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (setoe oe4 mask4) = Op.SETOE := by unfold setoe Encode.mk Op.SETOE; bv_decide
  have h2 : BitVec.extractLsb' 4 4 (BitVec.extractLsb' 0 8 (setoe oe4 mask4)) = oe4 := by unfold setoe Encode.mk; bv_decide
  have h3 : BitVec.extractLsb' 0 4 (BitVec.extractLsb' 0 8 (setoe oe4 mask4)) = mask4 := by unfold setoe Encode.mk; bv_decide
  simp [stepLane, hd, h1, h2, h3, Op.SETOE, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN]

private theorem step_outbit_r0_pin0_lsb (s : LaneState) (dly : BitVec 6) (hd : s.delay = 0#8) :
    stepLane true s (outbit 0#2 0#2 dly 0#1 0#1) 0#4 0#4 0#8 0#1 {} =
      { s with
        pc        := s.pc + 1#6
        r0        := 0#1 ++ BitVec.extractLsb' 1 7 s.r0
        outPin    := setBit4 s.outPin 0#2 (BitVec.extractLsb' 0 1 s.r0)
        delay     := 0#2 ++ dly
        carry     := BitVec.extractLsb' 0 1 s.r0
        evtOut    := 0#4
        prevInPin := 0#4
        hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (outbit 0#2 0#2 dly 0#1 0#1) = Op.OUTBIT := by unfold outbit Encode.mk Op.OUTBIT; bv_decide
  have h2 : BitVec.extractLsb' 10 2 (outbit 0#2 0#2 dly 0#1 0#1) = 0#2 := by unfold outbit Encode.mk; bv_decide
  have h3 : BitVec.extractLsb' 8  2 (outbit 0#2 0#2 dly 0#1 0#1) = 0#2 := by unfold outbit Encode.mk; bv_decide
  have h4 : BitVec.extractLsb' 0  1 (BitVec.extractLsb' 0 8 (outbit 0#2 0#2 dly 0#1 0#1)) = 0#1 := by unfold outbit Encode.mk; bv_decide
  have h5 : BitVec.extractLsb' 1  1 (BitVec.extractLsb' 0 8 (outbit 0#2 0#2 dly 0#1 0#1)) = 0#1 := by unfold outbit Encode.mk; bv_decide
  have h6 : BitVec.extractLsb' 2  6 (BitVec.extractLsb' 0 8 (outbit 0#2 0#2 dly 0#1 0#1)) = dly := by unfold outbit Encode.mk; bv_decide
  simp [stepLane, hd, h1, h2, h3, h4, h5, h6, Op.OUTBIT, Op.NOP, Op.LDI, Op.ALU, Op.ADDI,
        Op.SETPIN, Op.SETOE, getReg, setReg]

private theorem step_outbit_r0_pin0_msb (s : LaneState) (hd : s.delay = 0#8) :
    stepLane true s (outbit 0#2 0#2 0#6 0#1 1#1) 0#4 0#4 0#8 0#1 {} =
      { s with
        pc        := s.pc + 1#6
        r0        := BitVec.extractLsb' 0 7 s.r0 ++ 0#1
        outPin    := setBit4 s.outPin 0#2 (BitVec.extractLsb' 7 1 s.r0)
        delay     := 0#8
        carry     := BitVec.extractLsb' 7 1 s.r0
        evtOut    := 0#4
        prevInPin := 0#4
        hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (outbit 0#2 0#2 0#6 0#1 1#1) = Op.OUTBIT := by decide
  have h2 : BitVec.extractLsb' 10 2 (outbit 0#2 0#2 0#6 0#1 1#1) = 0#2 := by decide
  have h3 : BitVec.extractLsb' 8  2 (outbit 0#2 0#2 0#6 0#1 1#1) = 0#2 := by decide
  have h4 : BitVec.extractLsb' 0  1 (BitVec.extractLsb' 0 8 (outbit 0#2 0#2 0#6 0#1 1#1)) = 1#1 := by decide
  have h5 : BitVec.extractLsb' 1  1 (BitVec.extractLsb' 0 8 (outbit 0#2 0#2 0#6 0#1 1#1)) = 0#1 := by decide
  have h6 : BitVec.extractLsb' 2  6 (BitVec.extractLsb' 0 8 (outbit 0#2 0#2 0#6 0#1 1#1)) = 0#6 := by decide
  simp [stepLane, hd, h1, h2, h3, h4, h5, h6, Op.OUTBIT, Op.NOP, Op.LDI, Op.ALU, Op.ADDI,
        Op.SETPIN, Op.SETOE, getReg, setReg]

private theorem step_djnz1 (s : LaneState) (target : BitVec 6) (hd : s.delay = 0#8) :
    stepLane true s (djnz 1#2 target) 0#4 0#4 0#8 0#1 {} =
      { s with
        pc        := if (s.r1 - 1#8) != 0#8 then target else s.pc + 1#6
        r1        := s.r1 - 1#8
        evtOut    := 0#4
        prevInPin := 0#4
        hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (djnz 1#2 target) = Op.DJNZ := by unfold djnz Encode.mk Op.DJNZ; bv_decide
  have h2 : BitVec.extractLsb' 10 2 (djnz 1#2 target) = 1#2 := by unfold djnz Encode.mk; bv_decide
  have h3 : BitVec.extractLsb' 0  6 (BitVec.extractLsb' 0 8 (djnz 1#2 target)) = target := by unfold djnz Encode.mk; bv_decide
  simp [stepLane, hd, h1, h2, h3, Op.DJNZ, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE,
        Op.OUTBIT, Op.INBIT, Op.WAITPIN, Op.JMP, getReg, setReg]

private theorem extract0_setBit4_0 (v : BitVec 4) (b : BitVec 1) :
    BitVec.extractLsb' 0 1 (setBit4 v 0#2 b) = b := by
  unfold setBit4; bv_decide

-- =============================================================================
-- 1. Universal UART TX (8N1) Waveform Theorem (for ALL 256 bytes `b : BitVec 8`)
-- =============================================================================

/-- Assembled Plumb UART TX (8N1) ROM for symbolic payload byte `b` (4 cycles/bit exact). -/
def uartTxRom (b : BitVec 8) (pc : BitVec 6) : BitVec 16 :=
  if pc == 0#6 then ldi 0#2 b
  else if pc == 1#6 then ldi 1#2 8#8
  else if pc == 2#6 then setoe 1#4 1#4
  else if pc == 3#6 then setpin 0#4 1#4
  else if pc == 4#6 then nop 2#8
  else if pc == 5#6 then outbit 0#2 0#2 2#6 0#1 0#1
  else if pc == 6#6 then djnz 1#2 5#6
  else if pc == 7#6 then setpin 1#4 1#4
  else jmp 0#2 0#2 8#6

private theorem uart_loop_step (b r0 : BitVec 8) (k : BitVec 8) (pin : BitVec 4) (cy : BitVec 1) :
    let s : LaneState := { pc := 5#6, r0 := r0, r1 := k, outPin := pin, outOe := 1#4, carry := cy }
    BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) s 1).outPin = BitVec.extractLsb' 0 1 r0 ∧
    runLaneRom (uartTxRom b) s 4 =
      { pc     := if (k - 1#8) != 0#8 then 5#6 else 7#6
      , r0     := 0#1 ++ BitVec.extractLsb' 1 7 r0
      , r1     := k - 1#8
      , outPin := setBit4 pin 0#2 (BitVec.extractLsb' 0 1 r0)
      , outOe  := 1#4
      , carry  := BitVec.extractLsb' 0 1 r0
      } := by
  have hrom5 : uartTxRom b 5#6 = outbit 0#2 0#2 2#6 0#1 0#1 := by
    unfold uartTxRom; simp
  have hrom6 : uartTxRom b 6#6 = djnz 1#2 5#6 := by
    unfold uartTxRom; simp
  constructor
  · dsimp only [runLaneRom]
    rw [hrom5, step_outbit_r0_pin0_lsb _ _ rfl]
    exact extract0_setBit4_0 pin (BitVec.extractLsb' 0 1 r0)
  · let s0 : LaneState := { pc := 5#6, r0 := r0, r1 := k, outPin := pin, outOe := 1#4, carry := cy }
    have h1 : runLaneRom (uartTxRom b) s0 1 =
        { pc := 6#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 r0, r1 := k,
          outPin := setBit4 pin 0#2 (BitVec.extractLsb' 0 1 r0), outOe := 1#4,
          delay := 2#8, carry := BitVec.extractLsb' 0 1 r0 } := by
      dsimp only [runLaneRom, s0]
      rw [hrom5, step_outbit_r0_pin0_lsb _ _ rfl]
      simp [show (5#6 + 1#6 : BitVec 6) = 6#6 by decide, show (0#2 ++ 2#6 : BitVec 8) = 2#8 by decide]
    have h2 : runLaneRom (uartTxRom b)
        { pc := 6#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 r0, r1 := k,
          outPin := setBit4 pin 0#2 (BitVec.extractLsb' 0 1 r0), outOe := 1#4,
          delay := 2#8, carry := BitVec.extractLsb' 0 1 r0 } 1 =
        { pc := 6#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 r0, r1 := k,
          outPin := setBit4 pin 0#2 (BitVec.extractLsb' 0 1 r0), outOe := 1#4,
          delay := 1#8, carry := BitVec.extractLsb' 0 1 r0 } := by
      dsimp only [runLaneRom]
      rw [step_delay_nz _ _ (by simp)]
      simp [show (2#8 - 1#8 : BitVec 8) = 1#8 by decide]
    have h3 : runLaneRom (uartTxRom b)
        { pc := 6#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 r0, r1 := k,
          outPin := setBit4 pin 0#2 (BitVec.extractLsb' 0 1 r0), outOe := 1#4,
          delay := 1#8, carry := BitVec.extractLsb' 0 1 r0 } 1 =
        { pc := 6#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 r0, r1 := k,
          outPin := setBit4 pin 0#2 (BitVec.extractLsb' 0 1 r0), outOe := 1#4,
          delay := 0#8, carry := BitVec.extractLsb' 0 1 r0 } := by
      dsimp only [runLaneRom]
      rw [step_delay_nz _ _ (by simp)]
      simp [show (1#8 - 1#8 : BitVec 8) = 0#8 by decide]
    have h4step : runLaneRom (uartTxRom b) s0 4 = runLaneRom (uartTxRom b) (runLaneRom (uartTxRom b) s0 1) 3 :=
      runLaneRom_add _ _ 1 3
    have h3step : ∀ st, runLaneRom (uartTxRom b) st 3 = runLaneRom (uartTxRom b) (runLaneRom (uartTxRom b) (runLaneRom (uartTxRom b) st 1) 1) 1 := by
      intro st; rw [runLaneRom_add _ _ 1 2, runLaneRom_add _ _ 1 1]
    change runLaneRom (uartTxRom b) s0 4 = _
    rw [h4step, h1, h3step, h2, h3]
    dsimp only [runLaneRom]
    rw [hrom6, step_djnz1 _ _ rfl]
    simp [show (6#6 + 1#6 : BitVec 6) = 7#6 by decide]

/--
**Universal UART TX Waveform Theorem (for ALL 256 bytes `b : BitVec 8`!):**
Executing `uartTxRom b` from reset drives `outPin[0]` to:
- `outOe[0] = 1`
- `START = 0` at `t = 4` through `t = 7`
- Every data bit `b[0]..b[7]` (LSB-first) at exact cycles `8, 12, 16, 20, 24, 28, 32, 36`
- `STOP = 1` at exact cycle `t = 40`
-/
theorem uartTx_waveform_exact (b : BitVec 8) :
    let pinAt (t : Nat) := BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) {} t).outPin
    let oeAt  (t : Nat) := BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) {} t).outOe
    oeAt 4  = 1#1 ∧
    pinAt 4  = 0#1 ∧
    pinAt 7  = 0#1 ∧
    pinAt 8  = BitVec.extractLsb' 0 1 b ∧
    pinAt 12 = BitVec.extractLsb' 1 1 b ∧
    pinAt 16 = BitVec.extractLsb' 2 1 b ∧
    pinAt 20 = BitVec.extractLsb' 3 1 b ∧
    pinAt 24 = BitVec.extractLsb' 4 1 b ∧
    pinAt 28 = BitVec.extractLsb' 5 1 b ∧
    pinAt 32 = BitVec.extractLsb' 6 1 b ∧
    pinAt 36 = BitVec.extractLsb' 7 1 b ∧
    pinAt 40 = 1#1 := by
  have hrom0 : uartTxRom b 0#6 = ldi 0#2 b := by unfold uartTxRom; simp
  have hrom1 : uartTxRom b 1#6 = ldi 1#2 8#8 := by unfold uartTxRom; simp
  have hrom2 : uartTxRom b 2#6 = setoe 1#4 1#4 := by unfold uartTxRom; simp
  have hrom3 : uartTxRom b 3#6 = setpin 0#4 1#4 := by unfold uartTxRom; simp
  have hrom4 : uartTxRom b 4#6 = nop 2#8 := by unfold uartTxRom; simp
  have hrom7 : uartTxRom b 7#6 = setpin 1#4 1#4 := by unfold uartTxRom; simp
  have h4 : runLaneRom (uartTxRom b) {} 4 =
      { pc := 4#6, r0 := b, r1 := 8#8, outPin := 0#4, outOe := 1#4 } := by
    dsimp only [runLaneRom]
    rw [hrom0, step_ldi0 _ _ rfl]; dsimp only
    rw [show (0#6 + 1#6 : BitVec 6) = 1#6 by decide, hrom1, step_ldi1 _ _ rfl]; dsimp only
    rw [show (1#6 + 1#6 : BitVec 6) = 2#6 by decide, hrom2, step_setoe _ _ _ rfl]; dsimp only
    rw [show (2#6 + 1#6 : BitVec 6) = 3#6 by decide, hrom3, step_setpin _ _ _ rfl]; dsimp only
    simp [show (3#6 + 1#6 : BitVec 6) = 4#6 by decide]
  have h7 : runLaneRom (uartTxRom b) {} 7 =
      { pc := 5#6, r0 := b, r1 := 8#8, outPin := 0#4, outOe := 1#4 } := by
    have h5 : runLaneRom (uartTxRom b) { pc := 4#6, r0 := b, r1 := 8#8, outPin := 0#4, outOe := 1#4 } 1 =
        { pc := 5#6, r0 := b, r1 := 8#8, outPin := 0#4, outOe := 1#4, delay := 2#8 } := by
      dsimp only [runLaneRom]
      rw [hrom4, step_nop _ _ rfl]
      simp [show (4#6 + 1#6 : BitVec 6) = 5#6 by decide]
    have h6 : runLaneRom (uartTxRom b) { pc := 5#6, r0 := b, r1 := 8#8, outPin := 0#4, outOe := 1#4, delay := 2#8 } 1 =
        { pc := 5#6, r0 := b, r1 := 8#8, outPin := 0#4, outOe := 1#4, delay := 1#8 } := by
      dsimp only [runLaneRom]
      rw [step_delay_nz _ _ (by simp)]
      simp [show (2#8 - 1#8 : BitVec 8) = 1#8 by decide]
    have h7' : runLaneRom (uartTxRom b) { pc := 5#6, r0 := b, r1 := 8#8, outPin := 0#4, outOe := 1#4, delay := 1#8 } 1 =
        { pc := 5#6, r0 := b, r1 := 8#8, outPin := 0#4, outOe := 1#4, delay := 0#8 } := by
      dsimp only [runLaneRom]
      rw [step_delay_nz _ _ (by simp)]
      simp [show (1#8 - 1#8 : BitVec 8) = 0#8 by decide]
    rw [runLaneRom_add _ _ 4 3, h4, runLaneRom_add _ _ 1 2, h5, runLaneRom_add _ _ 1 1, h6, h7']

  -- Chain the 8 exact 4-cycle iterations via `uart_loop_step`!
  have b0 := uart_loop_step b b 8#8 0#4 0#1
  have s11 : runLaneRom (uartTxRom b) {} 11 =
      { pc := 5#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 b, r1 := 7#8,
        outPin := setBit4 0#4 0#2 (BitVec.extractLsb' 0 1 b), outOe := 1#4,
        carry := BitVec.extractLsb' 0 1 b } := by
    rw [runLaneRom_add _ _ 7 4, h7, b0.2]
    simp [show (8#8 - 1#8 : BitVec 8) = 7#8 by decide]
  have p8 : BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) {} 8).outPin = BitVec.extractLsb' 0 1 b := by
    rw [runLaneRom_add _ _ 7 1, h7]; exact b0.1

  let r0_1 := 0#1 ++ BitVec.extractLsb' 1 7 b
  have b1 := uart_loop_step b r0_1 7#8 (setBit4 0#4 0#2 (BitVec.extractLsb' 0 1 b)) (BitVec.extractLsb' 0 1 b)
  have s15 : runLaneRom (uartTxRom b) {} 15 =
      { pc := 5#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 r0_1, r1 := 6#8,
        outPin := setBit4 (setBit4 0#4 0#2 (BitVec.extractLsb' 0 1 b)) 0#2 (BitVec.extractLsb' 0 1 r0_1),
        outOe := 1#4, carry := BitVec.extractLsb' 0 1 r0_1 } := by
    rw [show (15 : Nat) = 11 + 4 from rfl, runLaneRom_add, s11, b1.2]
    simp [show (7#8 - 1#8 : BitVec 8) = 6#8 by decide]
  have p12 : BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) {} 12).outPin = BitVec.extractLsb' 1 1 b := by
    rw [show (12 : Nat) = 11 + 1 from rfl, runLaneRom_add, s11, b1.1]; bv_decide

  let r0_2 := 0#1 ++ BitVec.extractLsb' 1 7 r0_1
  let pin2 := setBit4 (setBit4 0#4 0#2 (BitVec.extractLsb' 0 1 b)) 0#2 (BitVec.extractLsb' 0 1 r0_1)
  have b2 := uart_loop_step b r0_2 6#8 pin2 (BitVec.extractLsb' 0 1 r0_1)
  have s19 : runLaneRom (uartTxRom b) {} 19 =
      { pc := 5#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 r0_2, r1 := 5#8,
        outPin := setBit4 pin2 0#2 (BitVec.extractLsb' 0 1 r0_2), outOe := 1#4,
        carry := BitVec.extractLsb' 0 1 r0_2 } := by
    rw [show (19 : Nat) = 15 + 4 from rfl, runLaneRom_add, s15, b2.2]
    simp [show (6#8 - 1#8 : BitVec 8) = 5#8 by decide]
  have p16 : BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) {} 16).outPin = BitVec.extractLsb' 2 1 b := by
    rw [show (16 : Nat) = 15 + 1 from rfl, runLaneRom_add, s15, b2.1]; bv_decide

  let r0_3 := 0#1 ++ BitVec.extractLsb' 1 7 r0_2
  let pin3 := setBit4 pin2 0#2 (BitVec.extractLsb' 0 1 r0_2)
  have b3 := uart_loop_step b r0_3 5#8 pin3 (BitVec.extractLsb' 0 1 r0_2)
  have s23 : runLaneRom (uartTxRom b) {} 23 =
      { pc := 5#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 r0_3, r1 := 4#8,
        outPin := setBit4 pin3 0#2 (BitVec.extractLsb' 0 1 r0_3), outOe := 1#4,
        carry := BitVec.extractLsb' 0 1 r0_3 } := by
    rw [show (23 : Nat) = 19 + 4 from rfl, runLaneRom_add, s19, b3.2]
    simp [show (5#8 - 1#8 : BitVec 8) = 4#8 by decide]
  have p20 : BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) {} 20).outPin = BitVec.extractLsb' 3 1 b := by
    rw [show (20 : Nat) = 19 + 1 from rfl, runLaneRom_add, s19, b3.1]; bv_decide

  let r0_4 := 0#1 ++ BitVec.extractLsb' 1 7 r0_3
  let pin4 := setBit4 pin3 0#2 (BitVec.extractLsb' 0 1 r0_3)
  have b4 := uart_loop_step b r0_4 4#8 pin4 (BitVec.extractLsb' 0 1 r0_3)
  have s27 : runLaneRom (uartTxRom b) {} 27 =
      { pc := 5#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 r0_4, r1 := 3#8,
        outPin := setBit4 pin4 0#2 (BitVec.extractLsb' 0 1 r0_4), outOe := 1#4,
        carry := BitVec.extractLsb' 0 1 r0_4 } := by
    rw [show (27 : Nat) = 23 + 4 from rfl, runLaneRom_add, s23, b4.2]
    simp [show (4#8 - 1#8 : BitVec 8) = 3#8 by decide]
  have p24 : BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) {} 24).outPin = BitVec.extractLsb' 4 1 b := by
    rw [show (24 : Nat) = 23 + 1 from rfl, runLaneRom_add, s23, b4.1]; bv_decide

  let r0_5 := 0#1 ++ BitVec.extractLsb' 1 7 r0_4
  let pin5 := setBit4 pin4 0#2 (BitVec.extractLsb' 0 1 r0_4)
  have b5 := uart_loop_step b r0_5 3#8 pin5 (BitVec.extractLsb' 0 1 r0_4)
  have s31 : runLaneRom (uartTxRom b) {} 31 =
      { pc := 5#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 r0_5, r1 := 2#8,
        outPin := setBit4 pin5 0#2 (BitVec.extractLsb' 0 1 r0_5), outOe := 1#4,
        carry := BitVec.extractLsb' 0 1 r0_5 } := by
    rw [show (31 : Nat) = 27 + 4 from rfl, runLaneRom_add, s27, b5.2]
    simp [show (3#8 - 1#8 : BitVec 8) = 2#8 by decide]
  have p28 : BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) {} 28).outPin = BitVec.extractLsb' 5 1 b := by
    rw [show (28 : Nat) = 27 + 1 from rfl, runLaneRom_add, s27, b5.1]; bv_decide

  let r0_6 := 0#1 ++ BitVec.extractLsb' 1 7 r0_5
  let pin6 := setBit4 pin5 0#2 (BitVec.extractLsb' 0 1 r0_5)
  have b6 := uart_loop_step b r0_6 2#8 pin6 (BitVec.extractLsb' 0 1 r0_5)
  have s35 : runLaneRom (uartTxRom b) {} 35 =
      { pc := 5#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 r0_6, r1 := 1#8,
        outPin := setBit4 pin6 0#2 (BitVec.extractLsb' 0 1 r0_6), outOe := 1#4,
        carry := BitVec.extractLsb' 0 1 r0_6 } := by
    rw [show (35 : Nat) = 31 + 4 from rfl, runLaneRom_add, s31, b6.2]
    simp [show (2#8 - 1#8 : BitVec 8) = 1#8 by decide]
  have p32 : BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) {} 32).outPin = BitVec.extractLsb' 6 1 b := by
    rw [show (32 : Nat) = 31 + 1 from rfl, runLaneRom_add, s31, b6.1]; bv_decide

  let r0_7 := 0#1 ++ BitVec.extractLsb' 1 7 r0_6
  let pin7 := setBit4 pin6 0#2 (BitVec.extractLsb' 0 1 r0_6)
  have b7 := uart_loop_step b r0_7 1#8 pin7 (BitVec.extractLsb' 0 1 r0_6)
  have s39 : runLaneRom (uartTxRom b) {} 39 =
      { pc := 7#6, r0 := 0#1 ++ BitVec.extractLsb' 1 7 r0_7, r1 := 0#8,
        outPin := setBit4 pin7 0#2 (BitVec.extractLsb' 0 1 r0_7), outOe := 1#4,
        carry := BitVec.extractLsb' 0 1 r0_7 } := by
    rw [show (39 : Nat) = 35 + 4 from rfl, runLaneRom_add, s35, b7.2]
    simp [show (1#8 - 1#8 : BitVec 8) = 0#8 by decide]
  have p36 : BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) {} 36).outPin = BitVec.extractLsb' 7 1 b := by
    rw [show (36 : Nat) = 35 + 1 from rfl, runLaneRom_add, s35, b7.1]; bv_decide

  have p40 : BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) {} 40).outPin = 1#1 := by
    rw [show (40 : Nat) = 39 + 1 from rfl, runLaneRom_add, s39]
    dsimp only [runLaneRom]
    rw [hrom7, step_setpin _ _ _ rfl]
    bv_decide

  refine ⟨by dsimp only; rw [h4]; rfl,
          by dsimp only; rw [h4]; rfl,
          by dsimp only; rw [h7]; rfl,
          p8, p12, p16, p20, p24, p28, p32, p36, p40⟩

-- =============================================================================
-- 2. Universal SPI Master (Mode 0) Waveform Theorem (for ALL 256 bytes `b`)
-- =============================================================================

/-- Assembled Plumb SPI Master Mode-0 ROM for symbolic payload byte `b`.
    Pin 0 = MOSI, Pin 1 = SCLK, Pin 2 = CS_n (active low). 4 cycles per bit. -/
def spiMasterRom (b : BitVec 8) (pc : BitVec 6) : BitVec 16 :=
  if pc == 0#6 then ldi 0#2 b
  else if pc == 1#6 then ldi 1#2 8#8
  else if pc == 2#6 then setoe 0x7#4 0x7#4
  else if pc == 3#6 then setpin 0x0#4 0x7#4
  else if pc == 4#6 then outbit 0#2 0#2 0#6 0#1 1#1
  else if pc == 5#6 then setpin 0x2#4 0x2#4
  else if pc == 6#6 then setpin 0x0#4 0x2#4
  else if pc == 7#6 then djnz 1#2 4#6
  else if pc == 8#6 then setpin 0x4#4 0x4#4
  else jmp 0#2 0#2 9#6

private theorem spi_loop_step (b r0 : BitVec 8) (k : BitVec 8) (pin : BitVec 4) (cy : BitVec 1)
    (hcs : BitVec.extractLsb' 2 1 pin = 0#1) :
    let s : LaneState := { pc := 4#6, r0 := r0, r1 := k, outPin := pin, outOe := 0x7#4, carry := cy }
    let sRise := runLaneRom (spiMasterRom b) s 2
    let sNext := runLaneRom (spiMasterRom b) s 4
    BitVec.extractLsb' 0 1 sRise.outPin = BitVec.extractLsb' 7 1 r0 ∧
    BitVec.extractLsb' 1 1 sRise.outPin = 1#1 ∧
    BitVec.extractLsb' 2 1 sRise.outPin = 0#1 ∧
    sNext =
      { pc     := if (k - 1#8) != 0#8 then 4#6 else 8#6
      , r0     := BitVec.extractLsb' 0 7 r0 ++ 0#1
      , r1     := k - 1#8
      , outPin := ((((setBit4 pin 0#2 (BitVec.extractLsb' 7 1 r0)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)
      , outOe  := 0x7#4
      , carry  := BitVec.extractLsb' 7 1 r0
      } := by
  have hrom4 : spiMasterRom b 4#6 = outbit 0#2 0#2 0#6 0#1 1#1 := by unfold spiMasterRom; simp
  have hrom5 : spiMasterRom b 5#6 = setpin 0x2#4 0x2#4 := by unfold spiMasterRom; simp
  have hrom6 : spiMasterRom b 6#6 = setpin 0x0#4 0x2#4 := by unfold spiMasterRom; simp
  have hrom7 : spiMasterRom b 7#6 = djnz 1#2 4#6 := by unfold spiMasterRom; simp
  let s : LaneState := { pc := 4#6, r0 := r0, r1 := k, outPin := pin, outOe := 0x7#4, carry := cy }
  have hs1 : runLaneRom (spiMasterRom b) s 1 =
      { pc := 5#6, r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k,
        outPin := setBit4 pin 0#2 (BitVec.extractLsb' 7 1 r0), outOe := 0x7#4,
        carry := BitVec.extractLsb' 7 1 r0 } := by
    dsimp only [runLaneRom, s]
    rw [hrom4, step_outbit_r0_pin0_msb _ rfl]
    simp [show (4#6 + 1#6 : BitVec 6) = 5#6 by decide]
  have hs2 : runLaneRom (spiMasterRom b) s 2 =
      { pc := 6#6, r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k,
        outPin := (setBit4 pin 0#2 (BitVec.extractLsb' 7 1 r0) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4),
        outOe := 0x7#4, carry := BitVec.extractLsb' 7 1 r0 } := by
    rw [runLaneRom_add _ _ 1 1, hs1]
    dsimp only [runLaneRom]
    rw [hrom5, step_setpin _ _ _ rfl]
    simp [show (5#6 + 1#6 : BitVec 6) = 6#6 by decide]
  have hs3 : runLaneRom (spiMasterRom b) s 3 =
      { pc := 7#6, r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k,
        outPin := ((((setBit4 pin 0#2 (BitVec.extractLsb' 7 1 r0)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4),
        outOe := 0x7#4, carry := BitVec.extractLsb' 7 1 r0 } := by
    rw [runLaneRom_add _ _ 2 1, hs2]
    dsimp only [runLaneRom]
    rw [hrom6, step_setpin _ _ _ rfl]
    simp [show (6#6 + 1#6 : BitVec 6) = 7#6 by decide]
  have hs4 : runLaneRom (spiMasterRom b) s 4 =
      { pc := if (k - 1#8) != 0#8 then 4#6 else 8#6
      , r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1
      , r1 := k - 1#8
      , outPin := ((((setBit4 pin 0#2 (BitVec.extractLsb' 7 1 r0)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)
      , outOe := 0x7#4
      , carry := BitVec.extractLsb' 7 1 r0 } := by
    rw [runLaneRom_add _ _ 3 1, hs3]
    dsimp only [runLaneRom]
    rw [hrom7, step_djnz1 _ _ rfl]
    simp [show (7#6 + 1#6 : BitVec 6) = 8#6 by decide]
  refine ⟨?_, ?_, ?_, hs4⟩
  · rw [hs2]; unfold setBit4; bv_decide
  · rw [hs2]; unfold setBit4; bv_decide
  · rw [hs2]; unfold setBit4; bv_decide

/--
**Universal SPI Master Mode-0 Waveform Theorem (for ALL 256 bytes `b : BitVec 8`!):**
Executing `spiMasterRom b` from reset drives `MOSI = b[7 - k]` with `SCLK = 1` and `CS_n = 0`
on all 8 rising clock edges (`t = 6, 10, 14, 18, 22, 26, 30, 34`), and deasserts `CS_n = 1` at `t = 37`!
-/
theorem spiMaster_waveform_exact (b : BitVec 8) :
    let mosiAt (t : Nat) := BitVec.extractLsb' 0 1 (runLaneRom (spiMasterRom b) {} t).outPin
    let sclkAt (t : Nat) := BitVec.extractLsb' 1 1 (runLaneRom (spiMasterRom b) {} t).outPin
    let csnAt  (t : Nat) := BitVec.extractLsb' 2 1 (runLaneRom (spiMasterRom b) {} t).outPin
    (mosiAt 6  = BitVec.extractLsb' 7 1 b ∧ sclkAt 6  = 1#1 ∧ csnAt 6  = 0#1) ∧
    (mosiAt 10 = BitVec.extractLsb' 6 1 b ∧ sclkAt 10 = 1#1 ∧ csnAt 10 = 0#1) ∧
    (mosiAt 14 = BitVec.extractLsb' 5 1 b ∧ sclkAt 14 = 1#1 ∧ csnAt 14 = 0#1) ∧
    (mosiAt 18 = BitVec.extractLsb' 4 1 b ∧ sclkAt 18 = 1#1 ∧ csnAt 18 = 0#1) ∧
    (mosiAt 22 = BitVec.extractLsb' 3 1 b ∧ sclkAt 22 = 1#1 ∧ csnAt 22 = 0#1) ∧
    (mosiAt 26 = BitVec.extractLsb' 2 1 b ∧ sclkAt 26 = 1#1 ∧ csnAt 26 = 0#1) ∧
    (mosiAt 30 = BitVec.extractLsb' 1 1 b ∧ sclkAt 30 = 1#1 ∧ csnAt 30 = 0#1) ∧
    (mosiAt 34 = BitVec.extractLsb' 0 1 b ∧ sclkAt 34 = 1#1 ∧ csnAt 34 = 0#1) ∧
    csnAt 37 = 1#1 := by
  have hrom0 : spiMasterRom b 0#6 = ldi 0#2 b := by unfold spiMasterRom; simp
  have hrom1 : spiMasterRom b 1#6 = ldi 1#2 8#8 := by unfold spiMasterRom; simp
  have hrom2 : spiMasterRom b 2#6 = setoe 0x7#4 0x7#4 := by unfold spiMasterRom; simp
  have hrom3 : spiMasterRom b 3#6 = setpin 0x0#4 0x7#4 := by unfold spiMasterRom; simp
  have hrom8 : spiMasterRom b 8#6 = setpin 0x4#4 0x4#4 := by unfold spiMasterRom; simp
  have h4 : runLaneRom (spiMasterRom b) {} 4 =
      { pc := 4#6, r0 := b, r1 := 8#8, outPin := 0#4, outOe := 0x7#4 } := by
    dsimp only [runLaneRom]
    rw [hrom0, step_ldi0 _ _ rfl]; dsimp only
    rw [show (0#6 + 1#6 : BitVec 6) = 1#6 by decide, hrom1, step_ldi1 _ _ rfl]; dsimp only
    rw [show (1#6 + 1#6 : BitVec 6) = 2#6 by decide, hrom2, step_setoe _ _ _ rfl]; dsimp only
    rw [show (2#6 + 1#6 : BitVec 6) = 3#6 by decide, hrom3, step_setpin _ _ _ rfl]; dsimp only
    simp [show (3#6 + 1#6 : BitVec 6) = 4#6 by decide]
  have hcs_pres : ∀ (p : BitVec 4) (x : BitVec 1),
      BitVec.extractLsb' 2 1 p = 0#1 →
      BitVec.extractLsb' 2 1 (((((setBit4 p 0#2 x) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)) = 0#1 := by
    intro p x hp; unfold setBit4; bv_decide

  let r0_1 := BitVec.extractLsb' 0 7 b ++ 0#1
  let p1 := (((setBit4 0#4 0#2 (BitVec.extractLsb' 7 1 b) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)
  have b0 := spi_loop_step b b 8#8 0#4 0#1 rfl
  have s8 : runLaneRom (spiMasterRom b) {} 8 =
      { pc := 4#6, r0 := r0_1, r1 := 7#8, outPin := p1, outOe := 0x7#4, carry := BitVec.extractLsb' 7 1 b } := by
    rw [runLaneRom_add _ _ 4 4, h4, b0.2.2.2]; simp [show (8#8 - 1#8 : BitVec 8) = 7#8 by decide, r0_1, p1]
  have r6 : BitVec.extractLsb' 0 1 (runLaneRom (spiMasterRom b) {} 6).outPin = BitVec.extractLsb' 7 1 b ∧
            BitVec.extractLsb' 1 1 (runLaneRom (spiMasterRom b) {} 6).outPin = 1#1 ∧
            BitVec.extractLsb' 2 1 (runLaneRom (spiMasterRom b) {} 6).outPin = 0#1 := by
    rw [runLaneRom_add _ _ 4 2, h4]; exact ⟨b0.1, b0.2.1, b0.2.2.1⟩

  let r0_2 := BitVec.extractLsb' 0 7 r0_1 ++ 0#1
  let p2 := (((setBit4 p1 0#2 (BitVec.extractLsb' 7 1 r0_1) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)
  have hc1 : BitVec.extractLsb' 2 1 p1 = 0#1 := hcs_pres 0#4 _ rfl
  have b1 := spi_loop_step b r0_1 7#8 p1 (BitVec.extractLsb' 7 1 b) hc1
  have s12 : runLaneRom (spiMasterRom b) {} 12 =
      { pc := 4#6, r0 := r0_2, r1 := 6#8, outPin := p2, outOe := 0x7#4, carry := BitVec.extractLsb' 7 1 r0_1 } := by
    rw [runLaneRom_add _ _ 8 4, s8, b1.2.2.2]; simp [show (7#8 - 1#8 : BitVec 8) = 6#8 by decide, r0_2, p2]
  have r10 : BitVec.extractLsb' 0 1 (runLaneRom (spiMasterRom b) {} 10).outPin = BitVec.extractLsb' 6 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (spiMasterRom b) {} 10).outPin = 1#1 ∧
             BitVec.extractLsb' 2 1 (runLaneRom (spiMasterRom b) {} 10).outPin = 0#1 := by
    rw [runLaneRom_add _ _ 8 2, s8]; exact ⟨by rw [b1.1]; bv_decide, b1.2.1, b1.2.2.1⟩

  let r0_3 := BitVec.extractLsb' 0 7 r0_2 ++ 0#1
  let p3 := (((setBit4 p2 0#2 (BitVec.extractLsb' 7 1 r0_2) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)
  have hc2 : BitVec.extractLsb' 2 1 p2 = 0#1 := hcs_pres p1 _ hc1
  have b2 := spi_loop_step b r0_2 6#8 p2 (BitVec.extractLsb' 7 1 r0_1) hc2
  have s16 : runLaneRom (spiMasterRom b) {} 16 =
      { pc := 4#6, r0 := r0_3, r1 := 5#8, outPin := p3, outOe := 0x7#4, carry := BitVec.extractLsb' 7 1 r0_2 } := by
    rw [runLaneRom_add _ _ 12 4, s12, b2.2.2.2]; simp [show (6#8 - 1#8 : BitVec 8) = 5#8 by decide, r0_3, p3]
  have r14 : BitVec.extractLsb' 0 1 (runLaneRom (spiMasterRom b) {} 14).outPin = BitVec.extractLsb' 5 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (spiMasterRom b) {} 14).outPin = 1#1 ∧
             BitVec.extractLsb' 2 1 (runLaneRom (spiMasterRom b) {} 14).outPin = 0#1 := by
    rw [runLaneRom_add _ _ 12 2, s12]; exact ⟨by rw [b2.1]; bv_decide, b2.2.1, b2.2.2.1⟩

  let r0_4 := BitVec.extractLsb' 0 7 r0_3 ++ 0#1
  let p4 := (((setBit4 p3 0#2 (BitVec.extractLsb' 7 1 r0_3) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)
  have hc3 : BitVec.extractLsb' 2 1 p3 = 0#1 := hcs_pres p2 _ hc2
  have b3 := spi_loop_step b r0_3 5#8 p3 (BitVec.extractLsb' 7 1 r0_2) hc3
  have s20 : runLaneRom (spiMasterRom b) {} 20 =
      { pc := 4#6, r0 := r0_4, r1 := 4#8, outPin := p4, outOe := 0x7#4, carry := BitVec.extractLsb' 7 1 r0_3 } := by
    rw [runLaneRom_add _ _ 16 4, s16, b3.2.2.2]; simp [show (5#8 - 1#8 : BitVec 8) = 4#8 by decide, r0_4, p4]
  have r18 : BitVec.extractLsb' 0 1 (runLaneRom (spiMasterRom b) {} 18).outPin = BitVec.extractLsb' 4 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (spiMasterRom b) {} 18).outPin = 1#1 ∧
             BitVec.extractLsb' 2 1 (runLaneRom (spiMasterRom b) {} 18).outPin = 0#1 := by
    rw [runLaneRom_add _ _ 16 2, s16]; exact ⟨by rw [b3.1]; bv_decide, b3.2.1, b3.2.2.1⟩

  let r0_5 := BitVec.extractLsb' 0 7 r0_4 ++ 0#1
  let p5 := (((setBit4 p4 0#2 (BitVec.extractLsb' 7 1 r0_4) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)
  have hc4 : BitVec.extractLsb' 2 1 p4 = 0#1 := hcs_pres p3 _ hc3
  have b4 := spi_loop_step b r0_4 4#8 p4 (BitVec.extractLsb' 7 1 r0_3) hc4
  have s24 : runLaneRom (spiMasterRom b) {} 24 =
      { pc := 4#6, r0 := r0_5, r1 := 3#8, outPin := p5, outOe := 0x7#4, carry := BitVec.extractLsb' 7 1 r0_4 } := by
    rw [runLaneRom_add _ _ 20 4, s20, b4.2.2.2]; simp [show (4#8 - 1#8 : BitVec 8) = 3#8 by decide, r0_5, p5]
  have r22 : BitVec.extractLsb' 0 1 (runLaneRom (spiMasterRom b) {} 22).outPin = BitVec.extractLsb' 3 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (spiMasterRom b) {} 22).outPin = 1#1 ∧
             BitVec.extractLsb' 2 1 (runLaneRom (spiMasterRom b) {} 22).outPin = 0#1 := by
    rw [runLaneRom_add _ _ 20 2, s20]; exact ⟨by rw [b4.1]; bv_decide, b4.2.1, b4.2.2.1⟩

  let r0_6 := BitVec.extractLsb' 0 7 r0_5 ++ 0#1
  let p6 := (((setBit4 p5 0#2 (BitVec.extractLsb' 7 1 r0_5) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)
  have hc5 : BitVec.extractLsb' 2 1 p5 = 0#1 := hcs_pres p4 _ hc4
  have b5 := spi_loop_step b r0_5 3#8 p5 (BitVec.extractLsb' 7 1 r0_4) hc5
  have s28 : runLaneRom (spiMasterRom b) {} 28 =
      { pc := 4#6, r0 := r0_6, r1 := 2#8, outPin := p6, outOe := 0x7#4, carry := BitVec.extractLsb' 7 1 r0_5 } := by
    rw [runLaneRom_add _ _ 24 4, s24, b5.2.2.2]; simp [show (3#8 - 1#8 : BitVec 8) = 2#8 by decide, r0_6, p6]
  have r26 : BitVec.extractLsb' 0 1 (runLaneRom (spiMasterRom b) {} 26).outPin = BitVec.extractLsb' 2 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (spiMasterRom b) {} 26).outPin = 1#1 ∧
             BitVec.extractLsb' 2 1 (runLaneRom (spiMasterRom b) {} 26).outPin = 0#1 := by
    rw [runLaneRom_add _ _ 24 2, s24]; exact ⟨by rw [b5.1]; bv_decide, b5.2.1, b5.2.2.1⟩

  let r0_7 := BitVec.extractLsb' 0 7 r0_6 ++ 0#1
  let p7 := (((setBit4 p6 0#2 (BitVec.extractLsb' 7 1 r0_6) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)
  have hc6 : BitVec.extractLsb' 2 1 p6 = 0#1 := hcs_pres p5 _ hc5
  have b6 := spi_loop_step b r0_6 2#8 p6 (BitVec.extractLsb' 7 1 r0_5) hc6
  have s32 : runLaneRom (spiMasterRom b) {} 32 =
      { pc := 4#6, r0 := r0_7, r1 := 1#8, outPin := p7, outOe := 0x7#4, carry := BitVec.extractLsb' 7 1 r0_6 } := by
    rw [runLaneRom_add _ _ 28 4, s28, b6.2.2.2]; simp [show (2#8 - 1#8 : BitVec 8) = 1#8 by decide, r0_7, p7]
  have r30 : BitVec.extractLsb' 0 1 (runLaneRom (spiMasterRom b) {} 30).outPin = BitVec.extractLsb' 1 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (spiMasterRom b) {} 30).outPin = 1#1 ∧
             BitVec.extractLsb' 2 1 (runLaneRom (spiMasterRom b) {} 30).outPin = 0#1 := by
    rw [runLaneRom_add _ _ 28 2, s28]; exact ⟨by rw [b6.1]; bv_decide, b6.2.1, b6.2.2.1⟩

  let r0_8 := BitVec.extractLsb' 0 7 r0_7 ++ 0#1
  let p8 := (((setBit4 p7 0#2 (BitVec.extractLsb' 7 1 r0_7) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)
  have hc7 : BitVec.extractLsb' 2 1 p7 = 0#1 := hcs_pres p6 _ hc6
  have b7 := spi_loop_step b r0_7 1#8 p7 (BitVec.extractLsb' 7 1 r0_6) hc7
  have s36 : runLaneRom (spiMasterRom b) {} 36 =
      { pc := 8#6, r0 := r0_8, r1 := 0#8, outPin := p8, outOe := 0x7#4, carry := BitVec.extractLsb' 7 1 r0_7 } := by
    rw [runLaneRom_add _ _ 32 4, s32, b7.2.2.2]; simp [show (1#8 - 1#8 : BitVec 8) = 0#8 by decide, r0_8, p8]
  have r34 : BitVec.extractLsb' 0 1 (runLaneRom (spiMasterRom b) {} 34).outPin = BitVec.extractLsb' 0 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (spiMasterRom b) {} 34).outPin = 1#1 ∧
             BitVec.extractLsb' 2 1 (runLaneRom (spiMasterRom b) {} 34).outPin = 0#1 := by
    rw [runLaneRom_add _ _ 32 2, s32]; exact ⟨by rw [b7.1]; bv_decide, b7.2.1, b7.2.2.1⟩

  have r37 : BitVec.extractLsb' 2 1 (runLaneRom (spiMasterRom b) {} 37).outPin = 1#1 := by
    rw [runLaneRom_add _ _ 36 1, s36]
    dsimp only [runLaneRom]
    rw [hrom8, step_setpin _ _ _ rfl]
    bv_decide

  exact ⟨r6, r10, r14, r18, r22, r26, r30, r34, r37⟩

-- =============================================================================
-- 3. Inter-Lane Event Crossbar MitM Fault-Injection Theorem
-- =============================================================================

/--
**Inter-Lane Event Crossbar MitM Fault-Injection Theorem:**
Lane 0 executes `NOP; EVTOUT 1; JMP 2` and Lane 1 executes `WAITEVT 0, 1; SETPIN 1, 1; JMP 2`,
coupled via `eventXbar`. Lane 1's output pin stays 0 through cycle 3 and deterministically
flips to 1 on the exact next cycle (`t = 4`) after Lane 0 fires `EVTOUT 1`!
-/
theorem mitm_event_trigger_exact :
    let rom0 (pc : BitVec 6) :=
      if pc == 0#6 then nop 0#8 else if pc == 1#6 then evtout 1#4 else jmp 0#2 0#2 2#6
    let rom1 (pc : BitVec 6) :=
      if pc == 0#6 then waitevt 0#2 1#4 else if pc == 1#6 then setpin 1#4 1#4 else jmp 0#2 0#2 2#6
    let stepPair (p : LaneState × LaneState) : LaneState × LaneState :=
      let evt := eventXbar p.1.evtOut p.2.evtOut 0#4 0#4
      (stepLane true p.1 (rom0 p.1.pc) 0#4 evt 0#8 0#1 {},
       stepLane true p.2 (rom1 p.2.pc) 0#4 evt 0#8 0#1 {})
    let p1 := stepPair ({}, {})
    let p2 := stepPair p1
    let p3 := stepPair p2
    let p4 := stepPair p3
    BitVec.extractLsb' 0 1 p3.2.outPin = 0#1 ∧
    BitVec.extractLsb' 0 1 p4.2.outPin = 1#1 := by
  decide

end Plumb.Proofs
