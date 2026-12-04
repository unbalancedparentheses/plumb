import Std.Tactic.BVDecide
import Plumb.Spec.ISA
import Plumb.Spec.Crossbar
import Plumb.Proofs.BitLemmas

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
  have h1 : BitVec.extractLsb' 12 4 (ldi 0#2 imm) = Op.LDI := by unfold ldi Encode.mk Op.LDI; (first | bv_bits_goal | plumb_bv_bits_all)
  have h2 : BitVec.extractLsb' 10 2 (ldi 0#2 imm) = 0#2 := by unfold ldi Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h3 : BitVec.extractLsb' 0 8 (ldi 0#2 imm) = imm := by unfold ldi Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  simp [stepLane, hd, h1, h2, h3, Op.LDI, Op.NOP, setReg]

private theorem step_ldi1 (s : LaneState) (imm : BitVec 8) (hd : s.delay = 0#8) :
    stepLane true s (ldi 1#2 imm) 0#4 0#4 0#8 0#1 {} =
      { s with pc := s.pc + 1#6, r1 := imm, evtOut := 0#4, prevInPin := 0#4, hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (ldi 1#2 imm) = Op.LDI := by unfold ldi Encode.mk Op.LDI; (first | bv_bits_goal | plumb_bv_bits_all)
  have h2 : BitVec.extractLsb' 10 2 (ldi 1#2 imm) = 1#2 := by unfold ldi Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h3 : BitVec.extractLsb' 0 8 (ldi 1#2 imm) = imm := by unfold ldi Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  simp [stepLane, hd, h1, h2, h3, Op.LDI, Op.NOP, setReg]

private theorem step_nop (s : LaneState) (dly : BitVec 8) (hd : s.delay = 0#8) :
    stepLane true s (nop dly) 0#4 0#4 0#8 0#1 {} =
      { s with pc := s.pc + 1#6, delay := dly, evtOut := 0#4, prevInPin := 0#4, hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (nop dly) = Op.NOP := by unfold nop Encode.mk Op.NOP; (first | bv_bits_goal | plumb_bv_bits_all)
  have h2 : BitVec.extractLsb' 0 8 (nop dly) = dly := by unfold nop Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  simp [stepLane, hd, h1, h2, Op.NOP]

private theorem step_setpin (s : LaneState) (val4 mask4 : BitVec 4) (hd : s.delay = 0#8) :
    stepLane true s (setpin val4 mask4) 0#4 0#4 0#8 0#1 {} =
      { s with pc := s.pc + 1#6, outPin := (s.outPin &&& (~~~mask4)) ||| (val4 &&& mask4),
               evtOut := 0#4, prevInPin := 0#4, hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (setpin val4 mask4) = Op.SETPIN := by unfold setpin Encode.mk Op.SETPIN; (first | bv_bits_goal | plumb_bv_bits_all)
  have h2 : BitVec.extractLsb' 4 4 (BitVec.extractLsb' 0 8 (setpin val4 mask4)) = val4 := by unfold setpin Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h3 : BitVec.extractLsb' 0 4 (BitVec.extractLsb' 0 8 (setpin val4 mask4)) = mask4 := by unfold setpin Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  simp [stepLane, hd, h1, h2, h3, Op.SETPIN, Op.NOP, Op.LDI, Op.ALU, Op.ADDI]

private theorem step_setoe (s : LaneState) (oe4 mask4 : BitVec 4) (hd : s.delay = 0#8) :
    stepLane true s (setoe oe4 mask4) 0#4 0#4 0#8 0#1 {} =
      { s with pc := s.pc + 1#6, outOe := (s.outOe &&& (~~~mask4)) ||| (oe4 &&& mask4),
               evtOut := 0#4, prevInPin := 0#4, hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (setoe oe4 mask4) = Op.SETOE := by unfold setoe Encode.mk Op.SETOE; (first | bv_bits_goal | plumb_bv_bits_all)
  have h2 : BitVec.extractLsb' 4 4 (BitVec.extractLsb' 0 8 (setoe oe4 mask4)) = oe4 := by unfold setoe Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h3 : BitVec.extractLsb' 0 4 (BitVec.extractLsb' 0 8 (setoe oe4 mask4)) = mask4 := by unfold setoe Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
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
  have h1 : BitVec.extractLsb' 12 4 (outbit 0#2 0#2 dly 0#1 0#1) = Op.OUTBIT := by unfold outbit Encode.mk Op.OUTBIT; (first | bv_bits_goal | plumb_bv_bits_all)
  have h2 : BitVec.extractLsb' 10 2 (outbit 0#2 0#2 dly 0#1 0#1) = 0#2 := by unfold outbit Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h3 : BitVec.extractLsb' 8  2 (outbit 0#2 0#2 dly 0#1 0#1) = 0#2 := by unfold outbit Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h4 : BitVec.extractLsb' 0  1 (BitVec.extractLsb' 0 8 (outbit 0#2 0#2 dly 0#1 0#1)) = 0#1 := by unfold outbit Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h5 : BitVec.extractLsb' 1  1 (BitVec.extractLsb' 0 8 (outbit 0#2 0#2 dly 0#1 0#1)) = 0#1 := by unfold outbit Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h6 : BitVec.extractLsb' 2  6 (BitVec.extractLsb' 0 8 (outbit 0#2 0#2 dly 0#1 0#1)) = dly := by unfold outbit Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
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
  have h1 : BitVec.extractLsb' 12 4 (djnz 1#2 target) = Op.DJNZ := by unfold djnz Encode.mk Op.DJNZ; (first | bv_bits_goal | plumb_bv_bits_all)
  have h2 : BitVec.extractLsb' 10 2 (djnz 1#2 target) = 1#2 := by unfold djnz Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h3 : BitVec.extractLsb' 0  6 (BitVec.extractLsb' 0 8 (djnz 1#2 target)) = target := by unfold djnz Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  simp [stepLane, hd, h1, h2, h3, Op.DJNZ, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE,
        Op.OUTBIT, Op.INBIT, Op.WAITPIN, Op.JMP, getReg, setReg]

private theorem extract0_setBit4_0 (v : BitVec 4) (b : BitVec 1) :
    BitVec.extractLsb' 0 1 (setBit4 v 0#2 b) = b := by
  unfold setBit4; (first | bv_bits_goal | plumb_bv_bits_all)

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
    rw [show (12 : Nat) = 11 + 1 from rfl, runLaneRom_add, s11, b1.1]; (first | bv_bits_goal | plumb_bv_bits_all)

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
    rw [show (16 : Nat) = 15 + 1 from rfl, runLaneRom_add, s15, b2.1]; (first | bv_bits_goal | plumb_bv_bits_all)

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
    rw [show (20 : Nat) = 19 + 1 from rfl, runLaneRom_add, s19, b3.1]; (first | bv_bits_goal | plumb_bv_bits_all)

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
    rw [show (24 : Nat) = 23 + 1 from rfl, runLaneRom_add, s23, b4.1]; (first | bv_bits_goal | plumb_bv_bits_all)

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
    rw [show (28 : Nat) = 27 + 1 from rfl, runLaneRom_add, s27, b5.1]; (first | bv_bits_goal | plumb_bv_bits_all)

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
    rw [show (32 : Nat) = 31 + 1 from rfl, runLaneRom_add, s31, b6.1]; (first | bv_bits_goal | plumb_bv_bits_all)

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
    rw [show (36 : Nat) = 35 + 1 from rfl, runLaneRom_add, s35, b7.1]; (first | bv_bits_goal | plumb_bv_bits_all)

  have p40 : BitVec.extractLsb' 0 1 (runLaneRom (uartTxRom b) {} 40).outPin = 1#1 := by
    rw [show (40 : Nat) = 39 + 1 from rfl, runLaneRom_add, s39]
    dsimp only [runLaneRom]
    rw [hrom7, step_setpin _ _ _ rfl]
    (first | bv_bits_goal | plumb_bv_bits_all)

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
  · rw [hs2]; unfold setBit4; (first | bv_bits_goal | plumb_bv_bits_all)
  · rw [hs2]; unfold setBit4; (first | bv_bits_goal | plumb_bv_bits_all)
  · rw [hs2]; unfold setBit4; (first | bv_bits_goal | plumb_bv_bits_all)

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
    intro p x hp; unfold setBit4; (first | bv_bits_goal | plumb_bv_bits_all)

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
    rw [runLaneRom_add _ _ 8 2, s8]; exact ⟨by rw [b1.1]; (first | bv_bits_goal | plumb_bv_bits_all), b1.2.1, b1.2.2.1⟩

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
    rw [runLaneRom_add _ _ 12 2, s12]; exact ⟨by rw [b2.1]; (first | bv_bits_goal | plumb_bv_bits_all), b2.2.1, b2.2.2.1⟩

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
    rw [runLaneRom_add _ _ 16 2, s16]; exact ⟨by rw [b3.1]; (first | bv_bits_goal | plumb_bv_bits_all), b3.2.1, b3.2.2.1⟩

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
    rw [runLaneRom_add _ _ 20 2, s20]; exact ⟨by rw [b4.1]; (first | bv_bits_goal | plumb_bv_bits_all), b4.2.1, b4.2.2.1⟩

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
    rw [runLaneRom_add _ _ 24 2, s24]; exact ⟨by rw [b5.1]; (first | bv_bits_goal | plumb_bv_bits_all), b5.2.1, b5.2.2.1⟩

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
    rw [runLaneRom_add _ _ 28 2, s28]; exact ⟨by rw [b6.1]; (first | bv_bits_goal | plumb_bv_bits_all), b6.2.1, b6.2.2.1⟩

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
    rw [runLaneRom_add _ _ 32 2, s32]; exact ⟨by rw [b7.1]; (first | bv_bits_goal | plumb_bv_bits_all), b7.2.1, b7.2.2.1⟩

  have r37 : BitVec.extractLsb' 2 1 (runLaneRom (spiMasterRom b) {} 37).outPin = 1#1 := by
    rw [runLaneRom_add _ _ 36 1, s36]
    dsimp only [runLaneRom]
    rw [hrom8, step_setpin _ _ _ rfl]
    (first | bv_bits_goal | plumb_bv_bits_all)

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

-- =============================================================================
-- 4. Universal UART RX (8N1) Waveform Recovery Theorem (for ALL 256 bytes `b`)
-- =============================================================================

/-- Run a single lane for `n` cycles with time-varying physical input pins `inAt t`. -/
def runLaneRomIn (rom : BitVec 6 → BitVec 16) (inAt : Nat → BitVec 4)
    (s : LaneState) : Nat → LaneState
  | 0 => s
  | n + 1 =>
    let sPrev := runLaneRomIn rom inAt s n
    stepLane true sPrev (rom sPrev.pc) (inAt n) 0#4 0#8 0#1 {}

private theorem runLaneRomIn_succ (rom : BitVec 6 → BitVec 16) (inAt : Nat → BitVec 4)
    (s : LaneState) (n : Nat) :
    runLaneRomIn rom inAt s (n + 1) =
      stepLane true (runLaneRomIn rom inAt s n) (rom (runLaneRomIn rom inAt s n).pc) (inAt n) 0#4 0#8 0#1 {} := rfl

private theorem step_delay_nz_in (s : LaneState) (inst : BitVec 16) (inP : BitVec 4) (hd : s.delay ≠ 0#8) :
    stepLane true s inst inP 0#4 0#8 0#1 {} =
      { s with delay := s.delay - 1#8, evtOut := 0#4, prevInPin := inP, hostTxVld := 0#1 } := by
  have hne : (s.delay != 0#8) = true := by simp [bne_iff_ne, hd]
  simp [stepLane, hne]

private theorem step_waitpin_fall0_in (s : LaneState) (dly : BitVec 8) (inP : BitVec 4)
    (hd : s.delay = 0#8) :
    stepLane true s (waitpin 3#2 0#2 dly) inP 0#4 0#8 0#1 {} =
      let met := (getBit4 s.prevInPin 0#2 == 1#1) && (getBit4 inP 0#2 == 0#1)
      if met then
        { s with pc := s.pc + 1#6, delay := dly, evtOut := 0#4, prevInPin := inP, hostTxVld := 0#1 }
      else
        { s with evtOut := 0#4, prevInPin := inP, hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (waitpin 3#2 0#2 dly) = Op.WAITPIN := by unfold waitpin Encode.mk Op.WAITPIN; (first | bv_bits_goal | plumb_bv_bits_all)
  have h2 : BitVec.extractLsb' 10 2 (waitpin 3#2 0#2 dly) = 3#2 := by unfold waitpin Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h3 : BitVec.extractLsb' 8  2 (waitpin 3#2 0#2 dly) = 0#2 := by unfold waitpin Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h4 : BitVec.extractLsb' 0  8 (waitpin 3#2 0#2 dly) = dly := by unfold waitpin Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  simp [stepLane, hd, h1, h2, h3, h4, Op.WAITPIN, Op.NOP, Op.LDI, Op.ALU, Op.ADDI,
        Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT]

private theorem step_ldi1_in (s : LaneState) (imm : BitVec 8) (inP : BitVec 4) (hd : s.delay = 0#8) :
    stepLane true s (ldi 1#2 imm) inP 0#4 0#8 0#1 {} =
      { s with pc := s.pc + 1#6, r1 := imm, evtOut := 0#4, prevInPin := inP, hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (ldi 1#2 imm) = Op.LDI := by unfold ldi Encode.mk Op.LDI; (first | bv_bits_goal | plumb_bv_bits_all)
  have h2 : BitVec.extractLsb' 10 2 (ldi 1#2 imm) = 1#2 := by unfold ldi Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h3 : BitVec.extractLsb' 0  8 (ldi 1#2 imm) = imm := by unfold ldi Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  simp [stepLane, hd, h1, h2, h3, Op.LDI, Op.NOP, setReg]

private theorem step_inbit_r0_pin0_lsb (s : LaneState) (dly : BitVec 6) (inP : BitVec 4) (hd : s.delay = 0#8) :
    stepLane true s (inbit 0#2 0#2 dly 0#1 0#1) inP 0#4 0#8 0#1 {} =
      { s with
        pc        := s.pc + 1#6
        r0        := getBit4 inP 0#2 ++ BitVec.extractLsb' 1 7 s.r0
        delay     := 0#2 ++ dly
        carry     := getBit4 inP 0#2
        evtOut    := 0#4
        prevInPin := inP
        hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (inbit 0#2 0#2 dly 0#1 0#1) = Op.INBIT := by unfold inbit Encode.mk Op.INBIT; (first | bv_bits_goal | plumb_bv_bits_all)
  have h2 : BitVec.extractLsb' 10 2 (inbit 0#2 0#2 dly 0#1 0#1) = 0#2 := by unfold inbit Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h3 : BitVec.extractLsb' 8  2 (inbit 0#2 0#2 dly 0#1 0#1) = 0#2 := by unfold inbit Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h4 : BitVec.extractLsb' 0  1 (BitVec.extractLsb' 0 8 (inbit 0#2 0#2 dly 0#1 0#1)) = 0#1 := by unfold inbit Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h5 : BitVec.extractLsb' 1  1 (BitVec.extractLsb' 0 8 (inbit 0#2 0#2 dly 0#1 0#1)) = 0#1 := by unfold inbit Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h6 : BitVec.extractLsb' 2  6 (BitVec.extractLsb' 0 8 (inbit 0#2 0#2 dly 0#1 0#1)) = dly := by unfold inbit Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  simp [stepLane, hd, h1, h2, h3, h4, h5, h6, Op.INBIT, Op.NOP, Op.LDI, Op.ALU, Op.ADDI,
        Op.SETPIN, Op.SETOE, Op.OUTBIT, getReg, setReg]

private theorem step_djnz1_in (s : LaneState) (target : BitVec 6) (inP : BitVec 4) (hd : s.delay = 0#8) :
    stepLane true s (djnz 1#2 target) inP 0#4 0#8 0#1 {} =
      { s with
        pc        := if (s.r1 - 1#8) != 0#8 then target else s.pc + 1#6
        r1        := s.r1 - 1#8
        evtOut    := 0#4
        prevInPin := inP
        hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (djnz 1#2 target) = Op.DJNZ := by unfold djnz Encode.mk Op.DJNZ; (first | bv_bits_goal | plumb_bv_bits_all)
  have h2 : BitVec.extractLsb' 10 2 (djnz 1#2 target) = 1#2 := by unfold djnz Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h3 : BitVec.extractLsb' 0  6 (BitVec.extractLsb' 0 8 (djnz 1#2 target)) = target := by unfold djnz Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  simp [stepLane, hd, h1, h2, h3, Op.DJNZ, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE,
        Op.OUTBIT, Op.INBIT, Op.WAITPIN, Op.JMP, getReg, setReg]

private theorem step_hosttx0_in (s : LaneState) (inP : BitVec 4) (hd : s.delay = 0#8) :
    stepLane true s (hostio 0#2 0#2) inP 0#4 0#8 0#1 {} =
      { s with
        pc        := s.pc + 1#6
        hostTx    := s.r0
        hostTxVld := 1#1
        evtOut    := 0#4
        prevInPin := inP } := by
  have h1 : BitVec.extractLsb' 12 4 (hostio 0#2 0#2) = Op.HOST_IO := by decide
  have h2 : BitVec.extractLsb' 10 2 (hostio 0#2 0#2) = 0#2 := by decide
  have h3 : BitVec.extractLsb' 8  2 (hostio 0#2 0#2) = 0#2 := by decide
  simp [stepLane, hd, h1, h2, h3, Op.HOST_IO, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE,
        Op.OUTBIT, Op.INBIT, Op.WAITPIN, Op.JMP, Op.DJNZ, Op.WAITR, Op.EVTOUT, Op.WAITEVT, Op.CODEC, getReg]

/-- Assembled Plumb UART RX (8N1, 4 cycles/bit) ROM. -/
def uartRxRom (pc : BitVec 6) : BitVec 16 :=
  if pc == 0#6 then waitpin 3#2 0#2 4#8
  else if pc == 1#6 then ldi 1#2 8#8
  else if pc == 2#6 then inbit 0#2 0#2 2#6 0#1 0#1
  else if pc == 3#6 then djnz 1#2 2#6
  else if pc == 4#6 then hostio 0#2 0#2
  else if pc == 5#6 then evtout 1#4
  else jmp 0#2 0#2 6#6

/-- Ideal 8N1 UART waveform (4 cycles/bit) for symbolic byte `b : BitVec 8` on `inPin[0]`:
    idle=1 at t=0, START=0 at t=1..4, bit k at t=5+4k..8+4k (sampled at center t=7+4k), STOP=1 at t≥37. -/
def uartRxWaveform (b : BitVec 8) (t : Nat) : BitVec 4 :=
  if t == 0 then 1#4
  else if t < 5 then 0#4
  else if t < 9  then 0#3 ++ BitVec.extractLsb' 0 1 b
  else if t < 13 then 0#3 ++ BitVec.extractLsb' 1 1 b
  else if t < 17 then 0#3 ++ BitVec.extractLsb' 2 1 b
  else if t < 21 then 0#3 ++ BitVec.extractLsb' 3 1 b
  else if t < 25 then 0#3 ++ BitVec.extractLsb' 4 1 b
  else if t < 29 then 0#3 ++ BitVec.extractLsb' 5 1 b
  else if t < 33 then 0#3 ++ BitVec.extractLsb' 6 1 b
  else if t < 37 then 0#3 ++ BitVec.extractLsb' 7 1 b
  else 1#4

private theorem getBit4_0_zext3 (x : BitVec 1) :
    getBit4 (0#3 ++ x) 0#2 = x := by
  unfold getBit4; (first | bv_bits_goal | plumb_bv_bits_all)

private theorem uartRx_bit_step (b : BitVec 8) (n : Nat) (r0 k : BitVec 8) (prev : BitVec 4) (cy : BitVec 1)
    (hs : runLaneRomIn uartRxRom (uartRxWaveform b) {} n =
          { pc := 2#6, r0 := r0, r1 := k, prevInPin := prev, carry := cy }) :
    runLaneRomIn uartRxRom (uartRxWaveform b) {} (n + 4) =
      { pc        := if (k - 1#8) != 0#8 then 2#6 else 4#6
      , r0        := getBit4 (uartRxWaveform b n) 0#2 ++ BitVec.extractLsb' 1 7 r0
      , r1        := k - 1#8
      , prevInPin := uartRxWaveform b (n + 3)
      , carry     := getBit4 (uartRxWaveform b n) 0#2
      } := by
  have hrom2 : uartRxRom 2#6 = inbit 0#2 0#2 2#6 0#1 0#1 := by unfold uartRxRom; simp
  have hrom3 : uartRxRom 3#6 = djnz 1#2 2#6 := by unfold uartRxRom; simp
  have h1 : runLaneRomIn uartRxRom (uartRxWaveform b) {} (n + 1) =
      { pc := 3#6, r0 := getBit4 (uartRxWaveform b n) 0#2 ++ BitVec.extractLsb' 1 7 r0, r1 := k,
        delay := 2#8, prevInPin := uartRxWaveform b n, carry := getBit4 (uartRxWaveform b n) 0#2 } := by
    rw [runLaneRomIn_succ, hs, hrom2, step_inbit_r0_pin0_lsb _ _ _ rfl]
    simp [show (2#6 + 1#6 : BitVec 6) = 3#6 by decide, show (0#2 ++ 2#6 : BitVec 8) = 2#8 by decide]
  have h2 : runLaneRomIn uartRxRom (uartRxWaveform b) {} (n + 2) =
      { pc := 3#6, r0 := getBit4 (uartRxWaveform b n) 0#2 ++ BitVec.extractLsb' 1 7 r0, r1 := k,
        delay := 1#8, prevInPin := uartRxWaveform b (n + 1), carry := getBit4 (uartRxWaveform b n) 0#2 } := by
    rw [runLaneRomIn_succ, h1, step_delay_nz_in _ _ _ (by simp)]
    simp [show (2#8 - 1#8 : BitVec 8) = 1#8 by decide]
  have h3 : runLaneRomIn uartRxRom (uartRxWaveform b) {} (n + 3) =
      { pc := 3#6, r0 := getBit4 (uartRxWaveform b n) 0#2 ++ BitVec.extractLsb' 1 7 r0, r1 := k,
        delay := 0#8, prevInPin := uartRxWaveform b (n + 2), carry := getBit4 (uartRxWaveform b n) 0#2 } := by
    rw [runLaneRomIn_succ, h2, step_delay_nz_in _ _ _ (by simp)]
    simp [show (1#8 - 1#8 : BitVec 8) = 0#8 by decide]
  rw [runLaneRomIn_succ, h3, hrom3, step_djnz1_in _ _ _ rfl]
  simp [show (3#6 + 1#6 : BitVec 6) = 4#6 by decide]

/--
**Universal UART RX (8N1) Recovery Theorem (for ALL 256 bytes `b : BitVec 8`!):**
Driving `uartRxWaveform b` onto `inPin[0]` causes Plumb's `uartRxRom` to detect the
falling START edge, sample all 8 LSB-first data bits at exact bit centers, and publish
the exact byte `b` on `hostTx` with `hostTxVld = 1` at cycle `t = 40`!
-/
theorem uartRx_waveform_exact (b : BitVec 8) :
    let st := runLaneRomIn uartRxRom (uartRxWaveform b) {} 40
    st.hostTx = b ∧ st.hostTxVld = 1#1 := by
  have hrom0 : uartRxRom 0#6 = waitpin 3#2 0#2 4#8 := by unfold uartRxRom; simp
  have hrom1 : uartRxRom 1#6 = ldi 1#2 8#8 := by unfold uartRxRom; simp
  have hrom4 : uartRxRom 4#6 = hostio 0#2 0#2 := by unfold uartRxRom; simp
  have hw0 : uartRxWaveform b 0 = 1#4 := by unfold uartRxWaveform; simp
  have hw1 : uartRxWaveform b 1 = 0#4 := by unfold uartRxWaveform; simp
  have hs1 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 1 = { prevInPin := 1#4 } := by
    rw [runLaneRomIn_succ]; dsimp only [runLaneRomIn]; rw [hrom0, step_waitpin_fall0_in _ _ _ rfl, hw0]; decide
  have hs2 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 2 = { pc := 1#6, delay := 4#8, prevInPin := 0#4 } := by
    rw [runLaneRomIn_succ, hs1, hrom0, step_waitpin_fall0_in _ _ _ rfl, hw1]; decide
  have hs3 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 3 = { pc := 1#6, delay := 3#8, prevInPin := uartRxWaveform b 2 } := by
    rw [runLaneRomIn_succ, hs2, step_delay_nz_in _ _ _ (by simp)]; simp [show (4#8 - 1#8 : BitVec 8) = 3#8 by decide]
  have hs4 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 4 = { pc := 1#6, delay := 2#8, prevInPin := uartRxWaveform b 3 } := by
    rw [runLaneRomIn_succ, hs3, step_delay_nz_in _ _ _ (by simp)]; simp [show (3#8 - 1#8 : BitVec 8) = 2#8 by decide]
  have hs5 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 5 = { pc := 1#6, delay := 1#8, prevInPin := uartRxWaveform b 4 } := by
    rw [runLaneRomIn_succ, hs4, step_delay_nz_in _ _ _ (by simp)]; simp [show (2#8 - 1#8 : BitVec 8) = 1#8 by decide]
  have hs6 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 6 = { pc := 1#6, delay := 0#8, prevInPin := uartRxWaveform b 5 } := by
    rw [runLaneRomIn_succ, hs5, step_delay_nz_in _ _ _ (by simp)]; simp [show (1#8 - 1#8 : BitVec 8) = 0#8 by decide]
  have hs7 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 7 = { pc := 2#6, r0 := 0#8, r1 := 8#8, prevInPin := uartRxWaveform b 6, carry := 0#1 } := by
    rw [runLaneRomIn_succ, hs6, hrom1, step_ldi1_in _ _ _ rfl]; simp [show (1#6 + 1#6 : BitVec 6) = 2#6 by decide]

  -- Sample bit 0..7 at exact centers t = 7, 11, 15, 19, 23, 27, 31, 35
  have hb0 : getBit4 (uartRxWaveform b 7)  0#2 = BitVec.extractLsb' 0 1 b := by unfold uartRxWaveform; simp [getBit4_0_zext3]
  have hb1 : getBit4 (uartRxWaveform b 11) 0#2 = BitVec.extractLsb' 1 1 b := by unfold uartRxWaveform; simp [getBit4_0_zext3]
  have hb2 : getBit4 (uartRxWaveform b 15) 0#2 = BitVec.extractLsb' 2 1 b := by unfold uartRxWaveform; simp [getBit4_0_zext3]
  have hb3 : getBit4 (uartRxWaveform b 19) 0#2 = BitVec.extractLsb' 3 1 b := by unfold uartRxWaveform; simp [getBit4_0_zext3]
  have hb4 : getBit4 (uartRxWaveform b 23) 0#2 = BitVec.extractLsb' 4 1 b := by unfold uartRxWaveform; simp [getBit4_0_zext3]
  have hb5 : getBit4 (uartRxWaveform b 27) 0#2 = BitVec.extractLsb' 5 1 b := by unfold uartRxWaveform; simp [getBit4_0_zext3]
  have hb6 : getBit4 (uartRxWaveform b 31) 0#2 = BitVec.extractLsb' 6 1 b := by unfold uartRxWaveform; simp [getBit4_0_zext3]
  have hb7 : getBit4 (uartRxWaveform b 35) 0#2 = BitVec.extractLsb' 7 1 b := by unfold uartRxWaveform; simp [getBit4_0_zext3]

  let r1 := BitVec.extractLsb' 0 1 b ++ BitVec.extractLsb' 1 7 0#8
  have s11 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 11 =
      { pc := 2#6, r0 := r1, r1 := 7#8, prevInPin := uartRxWaveform b 10, carry := BitVec.extractLsb' 0 1 b } := by
    have := uartRx_bit_step b 7 0#8 8#8 (uartRxWaveform b 6) 0#1 hs7
    rw [hb0] at this; simpa [show (8#8 - 1#8 : BitVec 8) = 7#8 by decide, r1] using this

  let r2 := BitVec.extractLsb' 1 1 b ++ BitVec.extractLsb' 1 7 r1
  have s15 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 15 =
      { pc := 2#6, r0 := r2, r1 := 6#8, prevInPin := uartRxWaveform b 14, carry := BitVec.extractLsb' 1 1 b } := by
    have := uartRx_bit_step b 11 r1 7#8 (uartRxWaveform b 10) (BitVec.extractLsb' 0 1 b) s11
    rw [hb1] at this; simpa [show (7#8 - 1#8 : BitVec 8) = 6#8 by decide, r2] using this

  let r3 := BitVec.extractLsb' 2 1 b ++ BitVec.extractLsb' 1 7 r2
  have s19 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 19 =
      { pc := 2#6, r0 := r3, r1 := 5#8, prevInPin := uartRxWaveform b 18, carry := BitVec.extractLsb' 2 1 b } := by
    have := uartRx_bit_step b 15 r2 6#8 (uartRxWaveform b 14) (BitVec.extractLsb' 1 1 b) s15
    rw [hb2] at this; simpa [show (6#8 - 1#8 : BitVec 8) = 5#8 by decide, r3] using this

  let r4 := BitVec.extractLsb' 3 1 b ++ BitVec.extractLsb' 1 7 r3
  have s23 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 23 =
      { pc := 2#6, r0 := r4, r1 := 4#8, prevInPin := uartRxWaveform b 22, carry := BitVec.extractLsb' 3 1 b } := by
    have := uartRx_bit_step b 19 r3 5#8 (uartRxWaveform b 18) (BitVec.extractLsb' 2 1 b) s19
    rw [hb3] at this; simpa [show (5#8 - 1#8 : BitVec 8) = 4#8 by decide, r4] using this

  let r5 := BitVec.extractLsb' 4 1 b ++ BitVec.extractLsb' 1 7 r4
  have s27 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 27 =
      { pc := 2#6, r0 := r5, r1 := 3#8, prevInPin := uartRxWaveform b 26, carry := BitVec.extractLsb' 4 1 b } := by
    have := uartRx_bit_step b 23 r4 4#8 (uartRxWaveform b 22) (BitVec.extractLsb' 3 1 b) s23
    rw [hb4] at this; simpa [show (4#8 - 1#8 : BitVec 8) = 3#8 by decide, r5] using this

  let r6 := BitVec.extractLsb' 5 1 b ++ BitVec.extractLsb' 1 7 r5
  have s31 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 31 =
      { pc := 2#6, r0 := r6, r1 := 2#8, prevInPin := uartRxWaveform b 30, carry := BitVec.extractLsb' 5 1 b } := by
    have := uartRx_bit_step b 27 r5 3#8 (uartRxWaveform b 26) (BitVec.extractLsb' 4 1 b) s27
    rw [hb5] at this; simpa [show (3#8 - 1#8 : BitVec 8) = 2#8 by decide, r6] using this

  let r7 := BitVec.extractLsb' 6 1 b ++ BitVec.extractLsb' 1 7 r6
  have s35 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 35 =
      { pc := 2#6, r0 := r7, r1 := 1#8, prevInPin := uartRxWaveform b 34, carry := BitVec.extractLsb' 6 1 b } := by
    have := uartRx_bit_step b 31 r6 2#8 (uartRxWaveform b 30) (BitVec.extractLsb' 5 1 b) s31
    rw [hb6] at this; simpa [show (2#8 - 1#8 : BitVec 8) = 1#8 by decide, r7] using this

  let r8 := BitVec.extractLsb' 7 1 b ++ BitVec.extractLsb' 1 7 r7
  have s39 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 39 =
      { pc := 4#6, r0 := r8, r1 := 0#8, prevInPin := uartRxWaveform b 38, carry := BitVec.extractLsb' 7 1 b } := by
    have := uartRx_bit_step b 35 r7 1#8 (uartRxWaveform b 34) (BitVec.extractLsb' 6 1 b) s35
    rw [hb7] at this; simpa [show (1#8 - 1#8 : BitVec 8) = 0#8 by decide, r8] using this

  have s40 : runLaneRomIn uartRxRom (uartRxWaveform b) {} 40 =
      { pc := 5#6, r0 := r8, r1 := 0#8, prevInPin := uartRxWaveform b 39, carry := BitVec.extractLsb' 7 1 b,
        hostTx := r8, hostTxVld := 1#1 } := by
    rw [runLaneRomIn_succ, s39, hrom4, step_hosttx0_in _ _ rfl]
    simp [show (4#6 + 1#6 : BitVec 6) = 5#6 by decide]

  rw [s40]
  refine ⟨?_, rfl⟩
  dsimp only [r8, r7, r6, r5, r4, r3, r2, r1]
  (first | bv_bits_goal | plumb_bv_bits_all)

-- =============================================================================
-- 5. Universal Open-Drain I2C Master Waveform Theorem (for ALL 256 bytes `b`)
-- =============================================================================

private theorem step_not0 (s : LaneState) (hd : s.delay = 0#8) :
    stepLane true s (alu AluSub.NOT 0#2 0#2) 0#4 0#4 0#8 0#1 {} =
      { s with pc := s.pc + 1#6, r0 := ~~~s.r0, evtOut := 0#4, prevInPin := 0#4, hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (alu AluSub.NOT 0#2 0#2) = Op.ALU := by decide
  have h2 : BitVec.extractLsb' 10 2 (alu AluSub.NOT 0#2 0#2) = 0#2 := by decide
  have h3 : BitVec.extractLsb' 8  2 (alu AluSub.NOT 0#2 0#2) = 0#2 := by decide
  have h4 : BitVec.extractLsb' 0  4 (BitVec.extractLsb' 0 8 (alu AluSub.NOT 0#2 0#2)) = AluSub.NOT := by decide
  simp only [stepLane, hd, h1, h2, h3, h4]
  simp [Op.ALU, Op.NOP, Op.LDI, AluSub.NOT, AluSub.MOV, AluSub.ADD,
        AluSub.SUB, AluSub.AND, AluSub.OR, AluSub.XOR, AluSub.INC, AluSub.DEC, AluSub.SHL,
        AluSub.SHR, AluSub.SHLC, AluSub.SHRC, AluSub.CMPEQ, AluSub.CMPLT, AluSub.SETC, getReg, setReg]

private theorem step_outbit_r0_oe0_msb (s : LaneState) (hd : s.delay = 0#8) :
    stepLane true s (outbit 0#2 0#2 0#6 1#1 1#1) 0#4 0#4 0#8 0#1 {} =
      { s with
        pc        := s.pc + 1#6
        r0        := BitVec.extractLsb' 0 7 s.r0 ++ 0#1
        outOe     := setBit4 s.outOe 0#2 (BitVec.extractLsb' 7 1 s.r0)
        delay     := 0#8
        carry     := BitVec.extractLsb' 7 1 s.r0
        evtOut    := 0#4
        prevInPin := 0#4
        hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (outbit 0#2 0#2 0#6 1#1 1#1) = Op.OUTBIT := by decide
  have h2 : BitVec.extractLsb' 10 2 (outbit 0#2 0#2 0#6 1#1 1#1) = 0#2 := by decide
  have h3 : BitVec.extractLsb' 8  2 (outbit 0#2 0#2 0#6 1#1 1#1) = 0#2 := by decide
  have h4 : BitVec.extractLsb' 0  1 (BitVec.extractLsb' 0 8 (outbit 0#2 0#2 0#6 1#1 1#1)) = 1#1 := by decide
  have h5 : BitVec.extractLsb' 1  1 (BitVec.extractLsb' 0 8 (outbit 0#2 0#2 0#6 1#1 1#1)) = 1#1 := by decide
  have h6 : BitVec.extractLsb' 2  6 (BitVec.extractLsb' 0 8 (outbit 0#2 0#2 0#6 1#1 1#1)) = 0#6 := by decide
  simp [stepLane, hd, h1, h2, h3, h4, h5, h6, Op.OUTBIT, Op.NOP, Op.LDI, Op.ALU, Op.ADDI,
        Op.SETPIN, Op.SETOE, getReg, setReg]

/-- Assembled Plumb Open-Drain I2C Master ROM for symbolic payload byte `b : BitVec 8`.
    Pin 0 = SDA (open-drain via outOe[0]), Pin 1 = SCL (open-drain via outOe[1]), outPin = 0 always. -/
def i2cMasterRom (b : BitVec 8) (pc : BitVec 6) : BitVec 16 :=
  if pc == 0#6 then setpin 0#4 3#4
  else if pc == 1#6 then setoe 0#4 3#4
  else if pc == 2#6 then ldi 0#2 b
  else if pc == 3#6 then alu AluSub.NOT 0#2 0#2
  else if pc == 4#6 then ldi 1#2 8#8
  else if pc == 5#6 then setoe 1#4 1#4
  else if pc == 6#6 then setoe 2#4 2#4
  else if pc == 7#6 then outbit 0#2 0#2 0#6 1#1 1#1
  else if pc == 8#6 then setoe 0#4 2#4
  else if pc == 9#6 then setoe 2#4 2#4
  else if pc == 10#6 then djnz 1#2 7#6
  else if pc == 11#6 then setoe 1#4 1#4
  else if pc == 12#6 then setoe 0#4 2#4
  else if pc == 13#6 then setoe 0#4 1#4
  else jmp 0#2 0#2 14#6

private theorem i2c_loop_step (b r0 : BitVec 8) (k : BitVec 8) (oe : BitVec 4) (cy : BitVec 1) :
    let s : LaneState := { pc := 7#6, r0 := r0, r1 := k, outPin := 0#4, outOe := oe, carry := cy }
    let sSclHi := runLaneRom (i2cMasterRom b) s 2
    let sNext  := runLaneRom (i2cMasterRom b) s 4
    sSclHi.outPin = 0#4 ∧
    BitVec.extractLsb' 0 1 sSclHi.outOe = BitVec.extractLsb' 7 1 r0 ∧
    BitVec.extractLsb' 1 1 sSclHi.outOe = 0#1 ∧
    sNext =
      { pc     := if (k - 1#8) != 0#8 then 7#6 else 11#6
      , r0     := BitVec.extractLsb' 0 7 r0 ++ 0#1
      , r1     := k - 1#8
      , outPin := 0#4
      , outOe  := ((((setBit4 oe 0#2 (BitVec.extractLsb' 7 1 r0)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)
      , carry  := BitVec.extractLsb' 7 1 r0
      } := by
  have hrom7  : i2cMasterRom b 7#6  = outbit 0#2 0#2 0#6 1#1 1#1 := by unfold i2cMasterRom; simp
  have hrom8  : i2cMasterRom b 8#6  = setoe 0#4 2#4 := by unfold i2cMasterRom; simp
  have hrom9  : i2cMasterRom b 9#6  = setoe 2#4 2#4 := by unfold i2cMasterRom; simp
  have hrom10 : i2cMasterRom b 10#6 = djnz 1#2 7#6 := by unfold i2cMasterRom; simp
  let s : LaneState := { pc := 7#6, r0 := r0, r1 := k, outPin := 0#4, outOe := oe, carry := cy }
  have hs1 : runLaneRom (i2cMasterRom b) s 1 =
      { pc := 8#6, r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k, outPin := 0#4,
        outOe := setBit4 oe 0#2 (BitVec.extractLsb' 7 1 r0), carry := BitVec.extractLsb' 7 1 r0 } := by
    dsimp only [runLaneRom, s]; rw [hrom7, step_outbit_r0_oe0_msb _ rfl]
    simp [show (7#6 + 1#6 : BitVec 6) = 8#6 by decide]
  have hs2 : runLaneRom (i2cMasterRom b) s 2 =
      { pc := 9#6, r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k, outPin := 0#4,
        outOe := (setBit4 oe 0#2 (BitVec.extractLsb' 7 1 r0) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4),
        carry := BitVec.extractLsb' 7 1 r0 } := by
    rw [runLaneRom_add _ _ 1 1, hs1]; dsimp only [runLaneRom]; rw [hrom8, step_setoe _ _ _ rfl]
    simp [show (8#6 + 1#6 : BitVec 6) = 9#6 by decide]
  have hs3 : runLaneRom (i2cMasterRom b) s 3 =
      { pc := 10#6, r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k, outPin := 0#4,
        outOe := ((((setBit4 oe 0#2 (BitVec.extractLsb' 7 1 r0)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4),
        carry := BitVec.extractLsb' 7 1 r0 } := by
    rw [runLaneRom_add _ _ 2 1, hs2]; dsimp only [runLaneRom]; rw [hrom9, step_setoe _ _ _ rfl]
    simp [show (9#6 + 1#6 : BitVec 6) = 10#6 by decide]
  have hs4 : runLaneRom (i2cMasterRom b) s 4 =
      { pc := if (k - 1#8) != 0#8 then 7#6 else 11#6,
        r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k - 1#8, outPin := 0#4,
        outOe := ((((setBit4 oe 0#2 (BitVec.extractLsb' 7 1 r0)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4),
        carry := BitVec.extractLsb' 7 1 r0 } := by
    rw [runLaneRom_add _ _ 3 1, hs3]; dsimp only [runLaneRom]; rw [hrom10, step_djnz1 _ _ rfl]
    simp [show (10#6 + 1#6 : BitVec 6) = 11#6 by decide]
  refine ⟨by rw [hs2], ?_, ?_, hs4⟩
  · rw [hs2]; unfold setBit4; (first | bv_bits_goal | plumb_bv_bits_all)
  · rw [hs2]; unfold setBit4; (first | bv_bits_goal | plumb_bv_bits_all)

/--
**Universal Open-Drain I2C Master Waveform Theorem (for ALL 256 bytes `b : BitVec 8`!):**
Executing `i2cMasterRom b` from reset:
- Preserves the open-drain invariant (`outPin = 0#4`, never actively drives HIGH!)
- Emits valid **START** at `t = 6` (`SDA_oe = 1` low while `SCL_oe = 0` released high)
- Drives every MSB-first data bit `~~~b[7 - k]` onto `SDA_oe` (so pull-up bus `SDA = b[7 - k]`)
  while `SCL_oe = 0` (high) at exact cycles `t = 9, 13, 17, 21, 25, 29, 33, 37`
- Emits valid **STOP** at `t = 41 -> 42` (`SDA_oe` transitions `1 -> 0` while `SCL_oe = 0` high)!
-/
theorem i2cMaster_waveform_exact (b : BitVec 8) :
    let pinAt (t : Nat) := (runLaneRom (i2cMasterRom b) {} t).outPin
    let sdaOe (t : Nat) := BitVec.extractLsb' 0 1 (runLaneRom (i2cMasterRom b) {} t).outOe
    let sclOe (t : Nat) := BitVec.extractLsb' 1 1 (runLaneRom (i2cMasterRom b) {} t).outOe
    (pinAt 6 = 0#4 ∧ sdaOe 6 = 1#1 ∧ sclOe 6 = 0#1) ∧
    (pinAt 9  = 0#4 ∧ ~~~sdaOe 9  = BitVec.extractLsb' 7 1 b ∧ sclOe 9  = 0#1) ∧
    (pinAt 13 = 0#4 ∧ ~~~sdaOe 13 = BitVec.extractLsb' 6 1 b ∧ sclOe 13 = 0#1) ∧
    (pinAt 17 = 0#4 ∧ ~~~sdaOe 17 = BitVec.extractLsb' 5 1 b ∧ sclOe 17 = 0#1) ∧
    (pinAt 21 = 0#4 ∧ ~~~sdaOe 21 = BitVec.extractLsb' 4 1 b ∧ sclOe 21 = 0#1) ∧
    (pinAt 25 = 0#4 ∧ ~~~sdaOe 25 = BitVec.extractLsb' 3 1 b ∧ sclOe 25 = 0#1) ∧
    (pinAt 29 = 0#4 ∧ ~~~sdaOe 29 = BitVec.extractLsb' 2 1 b ∧ sclOe 29 = 0#1) ∧
    (pinAt 33 = 0#4 ∧ ~~~sdaOe 33 = BitVec.extractLsb' 1 1 b ∧ sclOe 33 = 0#1) ∧
    (pinAt 37 = 0#4 ∧ ~~~sdaOe 37 = BitVec.extractLsb' 0 1 b ∧ sclOe 37 = 0#1) ∧
    (pinAt 41 = 0#4 ∧ sdaOe 41 = 1#1 ∧ sclOe 41 = 0#1 ∧
     pinAt 42 = 0#4 ∧ sdaOe 42 = 0#1 ∧ sclOe 42 = 0#1) := by
  have hrom0  : i2cMasterRom b 0#6  = setpin 0#4 3#4 := by unfold i2cMasterRom; simp
  have hrom1  : i2cMasterRom b 1#6  = setoe 0#4 3#4 := by unfold i2cMasterRom; simp
  have hrom2  : i2cMasterRom b 2#6  = ldi 0#2 b := by unfold i2cMasterRom; simp
  have hrom3  : i2cMasterRom b 3#6  = alu AluSub.NOT 0#2 0#2 := by unfold i2cMasterRom; simp
  have hrom4  : i2cMasterRom b 4#6  = ldi 1#2 8#8 := by unfold i2cMasterRom; simp
  have hrom5  : i2cMasterRom b 5#6  = setoe 1#4 1#4 := by unfold i2cMasterRom; simp
  have hrom6  : i2cMasterRom b 6#6  = setoe 2#4 2#4 := by unfold i2cMasterRom; simp
  have hrom11 : i2cMasterRom b 11#6 = setoe 1#4 1#4 := by unfold i2cMasterRom; simp
  have hrom12 : i2cMasterRom b 12#6 = setoe 0#4 2#4 := by unfold i2cMasterRom; simp
  have hrom13 : i2cMasterRom b 13#6 = setoe 0#4 1#4 := by unfold i2cMasterRom; simp

  have h6 : runLaneRom (i2cMasterRom b) {} 6 =
      { pc := 6#6, r0 := ~~~b, r1 := 8#8, outPin := 0#4, outOe := 1#4 } := by
    dsimp only [runLaneRom]
    rw [hrom0, step_setpin _ _ _ rfl]; dsimp only
    rw [show (0#6 + 1#6 : BitVec 6) = 1#6 by decide, hrom1, step_setoe _ _ _ rfl]; dsimp only
    rw [show (1#6 + 1#6 : BitVec 6) = 2#6 by decide, hrom2, step_ldi0 _ _ rfl]; dsimp only
    rw [show (2#6 + 1#6 : BitVec 6) = 3#6 by decide, hrom3, step_not0 _ rfl]; dsimp only
    rw [show (3#6 + 1#6 : BitVec 6) = 4#6 by decide, hrom4, step_ldi1 _ _ rfl]; dsimp only
    rw [show (4#6 + 1#6 : BitVec 6) = 5#6 by decide, hrom5, step_setoe _ _ _ rfl]; dsimp only
    simp [show (5#6 + 1#6 : BitVec 6) = 6#6 by decide]

  have h7 : runLaneRom (i2cMasterRom b) {} 7 =
      { pc := 7#6, r0 := ~~~b, r1 := 8#8, outPin := 0#4, outOe := 3#4 } := by
    rw [runLaneRom_add _ _ 6 1, h6]; dsimp only [runLaneRom]; rw [hrom6, step_setoe _ _ _ rfl]
    simp [show (6#6 + 1#6 : BitVec 6) = 7#6 by decide]

  let r0_0 := ~~~b
  let r0_1 := BitVec.extractLsb' 0 7 r0_0 ++ 0#1
  let oe1 := ((((setBit4 3#4 0#2 (BitVec.extractLsb' 7 1 r0_0)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)
  have b0 := i2c_loop_step b r0_0 8#8 3#4 0#1
  have s11 : runLaneRom (i2cMasterRom b) {} 11 =
      { pc := 7#6, r0 := r0_1, r1 := 7#8, outPin := 0#4, outOe := oe1, carry := BitVec.extractLsb' 7 1 r0_0 } := by
    rw [runLaneRom_add _ _ 7 4, h7, b0.2.2.2]; simp [show (8#8 - 1#8 : BitVec 8) = 7#8 by decide, r0_1, oe1]
  have c9 : (runLaneRom (i2cMasterRom b) {} 9).outPin = 0#4 ∧
            ~~~BitVec.extractLsb' 0 1 (runLaneRom (i2cMasterRom b) {} 9).outOe = BitVec.extractLsb' 7 1 b ∧
            BitVec.extractLsb' 1 1 (runLaneRom (i2cMasterRom b) {} 9).outOe = 0#1 := by
    rw [runLaneRom_add _ _ 7 2, h7]; exact ⟨b0.1, by rw [b0.2.1]; dsimp only [r0_0]; (first | bv_bits_goal | plumb_bv_bits_all), b0.2.2.1⟩

  let r0_2 := BitVec.extractLsb' 0 7 r0_1 ++ 0#1
  let oe2 := ((((setBit4 oe1 0#2 (BitVec.extractLsb' 7 1 r0_1)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)
  have b1 := i2c_loop_step b r0_1 7#8 oe1 (BitVec.extractLsb' 7 1 r0_0)
  have s15 : runLaneRom (i2cMasterRom b) {} 15 =
      { pc := 7#6, r0 := r0_2, r1 := 6#8, outPin := 0#4, outOe := oe2, carry := BitVec.extractLsb' 7 1 r0_1 } := by
    rw [runLaneRom_add _ _ 11 4, s11, b1.2.2.2]; simp [show (7#8 - 1#8 : BitVec 8) = 6#8 by decide, r0_2, oe2]
  have c13 : (runLaneRom (i2cMasterRom b) {} 13).outPin = 0#4 ∧
             ~~~BitVec.extractLsb' 0 1 (runLaneRom (i2cMasterRom b) {} 13).outOe = BitVec.extractLsb' 6 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (i2cMasterRom b) {} 13).outOe = 0#1 := by
    rw [runLaneRom_add _ _ 11 2, s11]; exact ⟨b1.1, by rw [b1.2.1]; dsimp only [r0_1, r0_0]; (first | bv_bits_goal | plumb_bv_bits_all), b1.2.2.1⟩

  let r0_3 := BitVec.extractLsb' 0 7 r0_2 ++ 0#1
  let oe3 := ((((setBit4 oe2 0#2 (BitVec.extractLsb' 7 1 r0_2)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)
  have b2 := i2c_loop_step b r0_2 6#8 oe2 (BitVec.extractLsb' 7 1 r0_1)
  have s19 : runLaneRom (i2cMasterRom b) {} 19 =
      { pc := 7#6, r0 := r0_3, r1 := 5#8, outPin := 0#4, outOe := oe3, carry := BitVec.extractLsb' 7 1 r0_2 } := by
    rw [runLaneRom_add _ _ 15 4, s15, b2.2.2.2]; simp [show (6#8 - 1#8 : BitVec 8) = 5#8 by decide, r0_3, oe3]
  have c17 : (runLaneRom (i2cMasterRom b) {} 17).outPin = 0#4 ∧
             ~~~BitVec.extractLsb' 0 1 (runLaneRom (i2cMasterRom b) {} 17).outOe = BitVec.extractLsb' 5 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (i2cMasterRom b) {} 17).outOe = 0#1 := by
    rw [runLaneRom_add _ _ 15 2, s15]; exact ⟨b2.1, by rw [b2.2.1]; dsimp only [r0_2, r0_1, r0_0]; (first | bv_bits_goal | plumb_bv_bits_all), b2.2.2.1⟩

  let r0_4 := BitVec.extractLsb' 0 7 r0_3 ++ 0#1
  let oe4 := ((((setBit4 oe3 0#2 (BitVec.extractLsb' 7 1 r0_3)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)
  have b3 := i2c_loop_step b r0_3 5#8 oe3 (BitVec.extractLsb' 7 1 r0_2)
  have s23 : runLaneRom (i2cMasterRom b) {} 23 =
      { pc := 7#6, r0 := r0_4, r1 := 4#8, outPin := 0#4, outOe := oe4, carry := BitVec.extractLsb' 7 1 r0_3 } := by
    rw [runLaneRom_add _ _ 19 4, s19, b3.2.2.2]; simp [show (5#8 - 1#8 : BitVec 8) = 4#8 by decide, r0_4, oe4]
  have c21 : (runLaneRom (i2cMasterRom b) {} 21).outPin = 0#4 ∧
             ~~~BitVec.extractLsb' 0 1 (runLaneRom (i2cMasterRom b) {} 21).outOe = BitVec.extractLsb' 4 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (i2cMasterRom b) {} 21).outOe = 0#1 := by
    rw [runLaneRom_add _ _ 19 2, s19]; exact ⟨b3.1, by rw [b3.2.1]; dsimp only [r0_3, r0_2, r0_1, r0_0]; (first | bv_bits_goal | plumb_bv_bits_all), b3.2.2.1⟩

  let r0_5 := BitVec.extractLsb' 0 7 r0_4 ++ 0#1
  let oe5 := ((((setBit4 oe4 0#2 (BitVec.extractLsb' 7 1 r0_4)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)
  have b4 := i2c_loop_step b r0_4 4#8 oe4 (BitVec.extractLsb' 7 1 r0_3)
  have s27 : runLaneRom (i2cMasterRom b) {} 27 =
      { pc := 7#6, r0 := r0_5, r1 := 3#8, outPin := 0#4, outOe := oe5, carry := BitVec.extractLsb' 7 1 r0_4 } := by
    rw [runLaneRom_add _ _ 23 4, s23, b4.2.2.2]; simp [show (4#8 - 1#8 : BitVec 8) = 3#8 by decide, r0_5, oe5]
  have c25 : (runLaneRom (i2cMasterRom b) {} 25).outPin = 0#4 ∧
             ~~~BitVec.extractLsb' 0 1 (runLaneRom (i2cMasterRom b) {} 25).outOe = BitVec.extractLsb' 3 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (i2cMasterRom b) {} 25).outOe = 0#1 := by
    rw [runLaneRom_add _ _ 23 2, s23]; exact ⟨b4.1, by rw [b4.2.1]; dsimp only [r0_4, r0_3, r0_2, r0_1, r0_0]; (first | bv_bits_goal | plumb_bv_bits_all), b4.2.2.1⟩

  let r0_6 := BitVec.extractLsb' 0 7 r0_5 ++ 0#1
  let oe6 := ((((setBit4 oe5 0#2 (BitVec.extractLsb' 7 1 r0_5)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)
  have b5 := i2c_loop_step b r0_5 3#8 oe5 (BitVec.extractLsb' 7 1 r0_4)
  have s31 : runLaneRom (i2cMasterRom b) {} 31 =
      { pc := 7#6, r0 := r0_6, r1 := 2#8, outPin := 0#4, outOe := oe6, carry := BitVec.extractLsb' 7 1 r0_5 } := by
    rw [runLaneRom_add _ _ 27 4, s27, b5.2.2.2]; simp [show (3#8 - 1#8 : BitVec 8) = 2#8 by decide, r0_6, oe6]
  have c29 : (runLaneRom (i2cMasterRom b) {} 29).outPin = 0#4 ∧
             ~~~BitVec.extractLsb' 0 1 (runLaneRom (i2cMasterRom b) {} 29).outOe = BitVec.extractLsb' 2 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (i2cMasterRom b) {} 29).outOe = 0#1 := by
    rw [runLaneRom_add _ _ 27 2, s27]; exact ⟨b5.1, by rw [b5.2.1]; dsimp only [r0_5, r0_4, r0_3, r0_2, r0_1, r0_0]; (first | bv_bits_goal | plumb_bv_bits_all), b5.2.2.1⟩

  let r0_7 := BitVec.extractLsb' 0 7 r0_6 ++ 0#1
  let oe7 := ((((setBit4 oe6 0#2 (BitVec.extractLsb' 7 1 r0_6)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)
  have b6 := i2c_loop_step b r0_6 2#8 oe6 (BitVec.extractLsb' 7 1 r0_5)
  have s35 : runLaneRom (i2cMasterRom b) {} 35 =
      { pc := 7#6, r0 := r0_7, r1 := 1#8, outPin := 0#4, outOe := oe7, carry := BitVec.extractLsb' 7 1 r0_6 } := by
    rw [runLaneRom_add _ _ 31 4, s31, b6.2.2.2]; simp [show (2#8 - 1#8 : BitVec 8) = 1#8 by decide, r0_7, oe7]
  have c33 : (runLaneRom (i2cMasterRom b) {} 33).outPin = 0#4 ∧
             ~~~BitVec.extractLsb' 0 1 (runLaneRom (i2cMasterRom b) {} 33).outOe = BitVec.extractLsb' 1 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (i2cMasterRom b) {} 33).outOe = 0#1 := by
    rw [runLaneRom_add _ _ 31 2, s31]; exact ⟨b6.1, by rw [b6.2.1]; dsimp only [r0_6, r0_5, r0_4, r0_3, r0_2, r0_1, r0_0]; (first | bv_bits_goal | plumb_bv_bits_all), b6.2.2.1⟩

  let r0_8 := BitVec.extractLsb' 0 7 r0_7 ++ 0#1
  let oe8 := ((((setBit4 oe7 0#2 (BitVec.extractLsb' 7 1 r0_7)) &&& ~~~0x2#4) ||| (0x0#4 &&& 0x2#4)) &&& ~~~0x2#4) ||| (0x2#4 &&& 0x2#4)
  have b7 := i2c_loop_step b r0_7 1#8 oe7 (BitVec.extractLsb' 7 1 r0_6)
  have s39 : runLaneRom (i2cMasterRom b) {} 39 =
      { pc := 11#6, r0 := r0_8, r1 := 0#8, outPin := 0#4, outOe := oe8, carry := BitVec.extractLsb' 7 1 r0_7 } := by
    rw [runLaneRom_add _ _ 35 4, s35, b7.2.2.2]; simp [show (1#8 - 1#8 : BitVec 8) = 0#8 by decide, r0_8, oe8]
  have c37 : (runLaneRom (i2cMasterRom b) {} 37).outPin = 0#4 ∧
             ~~~BitVec.extractLsb' 0 1 (runLaneRom (i2cMasterRom b) {} 37).outOe = BitVec.extractLsb' 0 1 b ∧
             BitVec.extractLsb' 1 1 (runLaneRom (i2cMasterRom b) {} 37).outOe = 0#1 := by
    rw [runLaneRom_add _ _ 35 2, s35]; exact ⟨b7.1, by rw [b7.2.1]; dsimp only [r0_7, r0_6, r0_5, r0_4, r0_3, r0_2, r0_1, r0_0]; (first | bv_bits_goal | plumb_bv_bits_all), b7.2.2.1⟩

  -- STOP sequence: pc 11 (SDA=low) -> pc 12 (SCL=high) -> pc 13 (SDA=high)
  have s40 : runLaneRom (i2cMasterRom b) {} 40 =
      { pc := 12#6, r0 := r0_8, r1 := 0#8, outPin := 0#4,
        outOe := (oe8 &&& ~~~1#4) ||| (1#4 &&& 1#4), carry := BitVec.extractLsb' 7 1 r0_7 } := by
    rw [runLaneRom_add _ _ 39 1, s39]; dsimp only [runLaneRom]; rw [hrom11, step_setoe _ _ _ rfl]
    simp [show (11#6 + 1#6 : BitVec 6) = 12#6 by decide]
  have s41 : runLaneRom (i2cMasterRom b) {} 41 =
      { pc := 13#6, r0 := r0_8, r1 := 0#8, outPin := 0#4,
        outOe := (((oe8 &&& ~~~1#4) ||| (1#4 &&& 1#4)) &&& ~~~2#4) ||| (0#4 &&& 2#4),
        carry := BitVec.extractLsb' 7 1 r0_7 } := by
    rw [runLaneRom_add _ _ 40 1, s40]; dsimp only [runLaneRom]; rw [hrom12, step_setoe _ _ _ rfl]
    simp [show (12#6 + 1#6 : BitVec 6) = 13#6 by decide]
  have s42 : runLaneRom (i2cMasterRom b) {} 42 =
      { pc := 14#6, r0 := r0_8, r1 := 0#8, outPin := 0#4,
        outOe := (((((oe8 &&& ~~~1#4) ||| (1#4 &&& 1#4)) &&& ~~~2#4) ||| (0#4 &&& 2#4)) &&& ~~~1#4) ||| (0#4 &&& 1#4),
        carry := BitVec.extractLsb' 7 1 r0_7 } := by
    rw [runLaneRom_add _ _ 41 1, s41]; dsimp only [runLaneRom]; rw [hrom13, step_setoe _ _ _ rfl]
    simp [show (13#6 + 1#6 : BitVec 6) = 14#6 by decide]

  have hstop41_sda : ∀ (x : BitVec 4), BitVec.extractLsb' 0 1 ((((x &&& ~~~1#4) ||| (1#4 &&& 1#4)) &&& ~~~2#4) ||| (0#4 &&& 2#4)) = 1#1 := by
    intro x; (first | bv_bits_goal | plumb_bv_bits_all)
  have hstop41_scl : ∀ (x : BitVec 4), BitVec.extractLsb' 1 1 ((((x &&& ~~~1#4) ||| (1#4 &&& 1#4)) &&& ~~~2#4) ||| (0#4 &&& 2#4)) = 0#1 := by
    intro x; (first | bv_bits_goal | plumb_bv_bits_all)
  have hstop42_sda : ∀ (x : BitVec 4), BitVec.extractLsb' 0 1 ((((((x &&& ~~~1#4) ||| (1#4 &&& 1#4)) &&& ~~~2#4) ||| (0#4 &&& 2#4)) &&& ~~~1#4) ||| (0#4 &&& 1#4)) = 0#1 := by
    intro x; (first | bv_bits_goal | plumb_bv_bits_all)
  have hstop42_scl : ∀ (x : BitVec 4), BitVec.extractLsb' 1 1 ((((((x &&& ~~~1#4) ||| (1#4 &&& 1#4)) &&& ~~~2#4) ||| (0#4 &&& 2#4)) &&& ~~~1#4) ||| (0#4 &&& 1#4)) = 0#1 := by
    intro x; (first | bv_bits_goal | plumb_bv_bits_all)

  refine ⟨⟨by dsimp only; rw [h6], by dsimp only; rw [h6]; dsimp only; decide, by dsimp only; rw [h6]; dsimp only; decide⟩,
          c9, c13, c17, c21, c25, c29, c33, c37,
          ⟨by dsimp only; rw [s41], by dsimp only; rw [s41]; exact hstop41_sda oe8, by dsimp only; rw [s41]; exact hstop41_scl oe8,
           by dsimp only; rw [s42], by dsimp only; rw [s42]; exact hstop42_sda oe8, by dsimp only; rw [s42]; exact hstop42_scl oe8⟩⟩

-- =============================================================================
-- 6. Universal WS2812B Pulse-Width Encoding Theorem (for ALL 256 bytes `b`)
-- =============================================================================

private theorem step_shl0 (s : LaneState) (hd : s.delay = 0#8) :
    stepLane true s (alu AluSub.SHL 0#2 0#2) 0#4 0#4 0#8 0#1 {} =
      { s with
        pc        := s.pc + 1#6
        r0        := BitVec.extractLsb' 0 7 s.r0 ++ 0#1
        carry     := BitVec.extractLsb' 7 1 s.r0
        evtOut    := 0#4
        prevInPin := 0#4
        hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (alu AluSub.SHL 0#2 0#2) = Op.ALU := by decide
  have h2 : BitVec.extractLsb' 10 2 (alu AluSub.SHL 0#2 0#2) = 0#2 := by decide
  have h3 : BitVec.extractLsb' 8  2 (alu AluSub.SHL 0#2 0#2) = 0#2 := by decide
  have h4 : BitVec.extractLsb' 0  4 (BitVec.extractLsb' 0 8 (alu AluSub.SHL 0#2 0#2)) = AluSub.SHL := by decide
  simp only [stepLane, hd, h1, h2, h3, h4]
  simp [Op.ALU, Op.NOP, Op.LDI, AluSub.SHL, AluSub.MOV, AluSub.ADD, AluSub.SUB, AluSub.AND,
        AluSub.OR, AluSub.XOR, AluSub.INC, AluSub.DEC, getReg, setReg]

private theorem step_jc (s : LaneState) (target : BitVec 6) (hd : s.delay = 0#8) :
    stepLane true s (jmp 3#2 0#2 target) 0#4 0#4 0#8 0#1 {} =
      { s with
        pc        := if s.carry == 1#1 then target else s.pc + 1#6
        evtOut    := 0#4
        prevInPin := 0#4
        hostTxVld := 0#1 } := by
  have h1 : BitVec.extractLsb' 12 4 (jmp 3#2 0#2 target) = Op.JMP := by unfold jmp Encode.mk Op.JMP; (first | bv_bits_goal | plumb_bv_bits_all)
  have h2 : BitVec.extractLsb' 10 2 (jmp 3#2 0#2 target) = 3#2 := by unfold jmp Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  have h3 : BitVec.extractLsb' 0  6 (BitVec.extractLsb' 0 8 (jmp 3#2 0#2 target)) = target := by unfold jmp Encode.mk; (first | bv_bits_goal | plumb_bv_bits_all)
  simp only [stepLane, hd, h1, h2, h3]
  simp [Op.JMP, Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN]

/-- Assembled Plumb WS2812B Pulse-Width ROM for symbolic color byte `b : BitVec 8` (6 cycles/bit exact):
    Bit 0 -> HIGH 3 cyc / LOW 3 cyc; Bit 1 -> HIGH 4 cyc / LOW 2 cyc. -/
def ws2812Rom (b : BitVec 8) (pc : BitVec 6) : BitVec 16 :=
  if pc == 0#6 then ldi 0#2 b
  else if pc == 1#6 then ldi 1#2 8#8
  else if pc == 2#6 then setoe 1#4 1#4
  else if pc == 3#6 then setpin 1#4 1#4
  else if pc == 4#6 then alu AluSub.SHL 0#2 0#2
  else if pc == 5#6 then jmp 3#2 0#2 9#6
  else if pc == 6#6 then setpin 0#4 1#4
  else if pc == 7#6 then nop 0#8
  else if pc == 8#6 then djnz 1#2 3#6
  else if pc == 9#6 then nop 0#8
  else if pc == 10#6 then setpin 0#4 1#4
  else if pc == 11#6 then djnz 1#2 3#6
  else jmp 0#2 0#2 12#6

private theorem ws2812_bit_step (b r0 k : BitVec 8) (cy : BitVec 1) :
    let s : LaneState := { pc := 3#6, r0 := r0, r1 := k, outPin := 0#4, outOe := 1#4, carry := cy }
    BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) s 1).outPin = 1#1 ∧
    BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) s 4).outPin = BitVec.extractLsb' 7 1 r0 ∧
    BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) s 5).outPin = 0#1 ∧
    runLaneRom (ws2812Rom b) s 6 =
      { pc := if (k - 1#8) != 0#8 then 3#6 else if BitVec.extractLsb' 7 1 r0 == 1#1 then 12#6 else 9#6
      , r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1
      , r1 := k - 1#8
      , outPin := 0#4
      , outOe := 1#4
      , carry := BitVec.extractLsb' 7 1 r0
      } := by
  have hr3  : ws2812Rom b 3#6  = setpin 1#4 1#4 := by unfold ws2812Rom; simp
  have hr4  : ws2812Rom b 4#6  = alu AluSub.SHL 0#2 0#2 := by unfold ws2812Rom; simp
  have hr5  : ws2812Rom b 5#6  = jmp 3#2 0#2 9#6 := by unfold ws2812Rom; simp
  have hr6  : ws2812Rom b 6#6  = setpin 0#4 1#4 := by unfold ws2812Rom; simp
  have hr7  : ws2812Rom b 7#6  = nop 0#8 := by unfold ws2812Rom; simp
  have hr8  : ws2812Rom b 8#6  = djnz 1#2 3#6 := by unfold ws2812Rom; simp
  have hr9  : ws2812Rom b 9#6  = nop 0#8 := by unfold ws2812Rom; simp
  have hr10 : ws2812Rom b 10#6 = setpin 0#4 1#4 := by unfold ws2812Rom; simp
  have hr11 : ws2812Rom b 11#6 = djnz 1#2 3#6 := by unfold ws2812Rom; simp
  let s : LaneState := { pc := 3#6, r0 := r0, r1 := k, outPin := 0#4, outOe := 1#4, carry := cy }
  have hs1 : runLaneRom (ws2812Rom b) s 1 =
      { pc := 4#6, r0 := r0, r1 := k, outPin := 1#4, outOe := 1#4, carry := cy } := by
    dsimp only [runLaneRom, s]; rw [hr3, step_setpin _ _ _ rfl]
    simp [show (3#6 + 1#6 : BitVec 6) = 4#6 by decide]
  have hs2 : runLaneRom (ws2812Rom b) s 2 =
      { pc := 5#6, r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k, outPin := 1#4, outOe := 1#4,
        carry := BitVec.extractLsb' 7 1 r0 } := by
    rw [runLaneRom_add _ _ 1 1, hs1]; dsimp only [runLaneRom]; rw [hr4, step_shl0 _ rfl]
    simp [show (4#6 + 1#6 : BitVec 6) = 5#6 by decide]
  have hs3 : runLaneRom (ws2812Rom b) s 3 =
      { pc := if BitVec.extractLsb' 7 1 r0 == 1#1 then 9#6 else 6#6,
        r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k, outPin := 1#4, outOe := 1#4,
        carry := BitVec.extractLsb' 7 1 r0 } := by
    rw [runLaneRom_add _ _ 2 1, hs2]; dsimp only [runLaneRom]; rw [hr5, step_jc _ _ rfl]
    simp [show (5#6 + 1#6 : BitVec 6) = 6#6 by decide]
  have hbit : BitVec.extractLsb' 7 1 r0 = 0#1 ∨ BitVec.extractLsb' 7 1 r0 = 1#1 := by (first | bv_bits_goal | plumb_bv_bits_all)
  rcases hbit with hb | hb
  · have hs4 : runLaneRom (ws2812Rom b) s 4 =
        { pc := 7#6, r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k, outPin := 0#4, outOe := 1#4, carry := 0#1 } := by
      rw [runLaneRom_add _ _ 3 1, hs3, hb]; dsimp only [runLaneRom]
      simp only [show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [hr6, step_setpin _ _ _ rfl]; simp [show (6#6 + 1#6 : BitVec 6) = 7#6 by decide]
    have hs5 : runLaneRom (ws2812Rom b) s 5 =
        { pc := 8#6, r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k, outPin := 0#4, outOe := 1#4, carry := 0#1 } := by
      rw [runLaneRom_add _ _ 4 1, hs4]; dsimp only [runLaneRom]; rw [hr7, step_nop _ _ rfl]
      simp [show (7#6 + 1#6 : BitVec 6) = 8#6 by decide]
    have hs6 : runLaneRom (ws2812Rom b) s 6 =
        { pc := if (k - 1#8) != 0#8 then 3#6 else 9#6,
          r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k - 1#8, outPin := 0#4, outOe := 1#4, carry := 0#1 } := by
      rw [runLaneRom_add _ _ 5 1, hs5]; dsimp only [runLaneRom]; rw [hr8, step_djnz1 _ _ rfl]
      simp [show (8#6 + 1#6 : BitVec 6) = 9#6 by decide]
    refine ⟨by rw [hs1]; dsimp only; decide, by rw [hs4, hb]; dsimp only; decide, by rw [hs5]; dsimp only; decide, by rw [hs6, hb]; simp⟩
  · have hs4 : runLaneRom (ws2812Rom b) s 4 =
        { pc := 10#6, r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k, outPin := 1#4, outOe := 1#4, carry := 1#1 } := by
      rw [runLaneRom_add _ _ 3 1, hs3, hb]; dsimp only [runLaneRom]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hr9, step_nop _ _ rfl]; simp [show (9#6 + 1#6 : BitVec 6) = 10#6 by decide]
    have hs5 : runLaneRom (ws2812Rom b) s 5 =
        { pc := 11#6, r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k, outPin := 0#4, outOe := 1#4, carry := 1#1 } := by
      rw [runLaneRom_add _ _ 4 1, hs4]; dsimp only [runLaneRom]; rw [hr10, step_setpin _ _ _ rfl]
      simp [show (10#6 + 1#6 : BitVec 6) = 11#6 by decide]
    have hs6 : runLaneRom (ws2812Rom b) s 6 =
        { pc := if (k - 1#8) != 0#8 then 3#6 else 12#6,
          r0 := BitVec.extractLsb' 0 7 r0 ++ 0#1, r1 := k - 1#8, outPin := 0#4, outOe := 1#4, carry := 1#1 } := by
      rw [runLaneRom_add _ _ 5 1, hs5]; dsimp only [runLaneRom]; rw [hr11, step_djnz1 _ _ rfl]
      simp [show (11#6 + 1#6 : BitVec 6) = 12#6 by decide]
    refine ⟨by rw [hs1]; dsimp only; decide, by rw [hs4, hb]; dsimp only; decide, by rw [hs5]; dsimp only; decide, by rw [hs6, hb]; simp⟩

/--
**Universal WS2812B Pulse-Width Waveform Theorem (for ALL 256 color bytes `b : BitVec 8`!):**
For every bit `k ∈ {0..7}` (MSB-first, 6 cycles/bit exact):
- Rising edge at `t = 4 + 6*k` (`pin = 1`)
- Asymmetric duty-cycle discrimination point at `t = 7 + 6*k`: **`pin = b[7 - k]`** (`0` for `T0H=3`, `1` for `T1H=4`)
- Low recovery at `t = 8 + 6*k` (`pin = 0`)!
-/
theorem ws2812b_pulse_width_exact (b : BitVec 8) :
    let pinAt (t : Nat) := BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} t).outPin
    (pinAt 4  = 1#1 ∧ pinAt 7  = BitVec.extractLsb' 7 1 b ∧ pinAt 8  = 0#1) ∧
    (pinAt 10 = 1#1 ∧ pinAt 13 = BitVec.extractLsb' 6 1 b ∧ pinAt 14 = 0#1) ∧
    (pinAt 16 = 1#1 ∧ pinAt 19 = BitVec.extractLsb' 5 1 b ∧ pinAt 20 = 0#1) ∧
    (pinAt 22 = 1#1 ∧ pinAt 25 = BitVec.extractLsb' 4 1 b ∧ pinAt 26 = 0#1) ∧
    (pinAt 28 = 1#1 ∧ pinAt 31 = BitVec.extractLsb' 3 1 b ∧ pinAt 32 = 0#1) ∧
    (pinAt 34 = 1#1 ∧ pinAt 37 = BitVec.extractLsb' 2 1 b ∧ pinAt 38 = 0#1) ∧
    (pinAt 40 = 1#1 ∧ pinAt 43 = BitVec.extractLsb' 1 1 b ∧ pinAt 44 = 0#1) ∧
    (pinAt 46 = 1#1 ∧ pinAt 49 = BitVec.extractLsb' 0 1 b ∧ pinAt 50 = 0#1) := by
  have hr0 : ws2812Rom b 0#6 = ldi 0#2 b := by unfold ws2812Rom; simp
  have hr1 : ws2812Rom b 1#6 = ldi 1#2 8#8 := by unfold ws2812Rom; simp
  have hr2 : ws2812Rom b 2#6 = setoe 1#4 1#4 := by unfold ws2812Rom; simp
  have h3 : runLaneRom (ws2812Rom b) {} 3 =
      { pc := 3#6, r0 := b, r1 := 8#8, outPin := 0#4, outOe := 1#4 } := by
    dsimp only [runLaneRom]
    rw [hr0, step_ldi0 _ _ rfl]; dsimp only
    rw [show (0#6 + 1#6 : BitVec 6) = 1#6 by decide, hr1, step_ldi1 _ _ rfl]; dsimp only
    rw [show (1#6 + 1#6 : BitVec 6) = 2#6 by decide, hr2, step_setoe _ _ _ rfl]; dsimp only
    simp [show (2#6 + 1#6 : BitVec 6) = 3#6 by decide]

  let r1 := BitVec.extractLsb' 0 7 b ++ 0#1
  have b0 := ws2812_bit_step b b 8#8 0#1
  have s9 : runLaneRom (ws2812Rom b) {} 9 =
      { pc := 3#6, r0 := r1, r1 := 7#8, outPin := 0#4, outOe := 1#4, carry := BitVec.extractLsb' 7 1 b } := by
    rw [runLaneRom_add _ _ 3 6, h3, b0.2.2.2]; simp [show (8#8 - 1#8 : BitVec 8) = 7#8 by decide, r1]
  have w0 : BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 4).outPin = 1#1 ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 7).outPin = BitVec.extractLsb' 7 1 b ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 8).outPin = 0#1 := by
    exact ⟨by rw [runLaneRom_add _ _ 3 1, h3]; exact b0.1,
           by rw [runLaneRom_add _ _ 3 4, h3]; exact b0.2.1,
           by rw [runLaneRom_add _ _ 3 5, h3]; exact b0.2.2.1⟩

  let r2 := BitVec.extractLsb' 0 7 r1 ++ 0#1
  have b1 := ws2812_bit_step b r1 7#8 (BitVec.extractLsb' 7 1 b)
  have s15 : runLaneRom (ws2812Rom b) {} 15 =
      { pc := 3#6, r0 := r2, r1 := 6#8, outPin := 0#4, outOe := 1#4, carry := BitVec.extractLsb' 7 1 r1 } := by
    rw [runLaneRom_add _ _ 9 6, s9, b1.2.2.2]; simp [show (7#8 - 1#8 : BitVec 8) = 6#8 by decide, r2]
  have w1 : BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 10).outPin = 1#1 ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 13).outPin = BitVec.extractLsb' 6 1 b ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 14).outPin = 0#1 := by
    exact ⟨by rw [runLaneRom_add _ _ 9 1, s9]; exact b1.1,
           by rw [runLaneRom_add _ _ 9 4, s9, b1.2.1]; (first | bv_bits_goal | plumb_bv_bits_all),
           by rw [runLaneRom_add _ _ 9 5, s9]; exact b1.2.2.1⟩

  let r3 := BitVec.extractLsb' 0 7 r2 ++ 0#1
  have b2 := ws2812_bit_step b r2 6#8 (BitVec.extractLsb' 7 1 r1)
  have s21 : runLaneRom (ws2812Rom b) {} 21 =
      { pc := 3#6, r0 := r3, r1 := 5#8, outPin := 0#4, outOe := 1#4, carry := BitVec.extractLsb' 7 1 r2 } := by
    rw [runLaneRom_add _ _ 15 6, s15, b2.2.2.2]; simp [show (6#8 - 1#8 : BitVec 8) = 5#8 by decide, r3]
  have w2 : BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 16).outPin = 1#1 ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 19).outPin = BitVec.extractLsb' 5 1 b ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 20).outPin = 0#1 := by
    exact ⟨by rw [runLaneRom_add _ _ 15 1, s15]; exact b2.1,
           by rw [runLaneRom_add _ _ 15 4, s15, b2.2.1]; (first | bv_bits_goal | plumb_bv_bits_all),
           by rw [runLaneRom_add _ _ 15 5, s15]; exact b2.2.2.1⟩

  let r4 := BitVec.extractLsb' 0 7 r3 ++ 0#1
  have b3 := ws2812_bit_step b r3 5#8 (BitVec.extractLsb' 7 1 r2)
  have s27 : runLaneRom (ws2812Rom b) {} 27 =
      { pc := 3#6, r0 := r4, r1 := 4#8, outPin := 0#4, outOe := 1#4, carry := BitVec.extractLsb' 7 1 r3 } := by
    rw [runLaneRom_add _ _ 21 6, s21, b3.2.2.2]; simp [show (5#8 - 1#8 : BitVec 8) = 4#8 by decide, r4]
  have w3 : BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 22).outPin = 1#1 ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 25).outPin = BitVec.extractLsb' 4 1 b ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 26).outPin = 0#1 := by
    exact ⟨by rw [runLaneRom_add _ _ 21 1, s21]; exact b3.1,
           by rw [runLaneRom_add _ _ 21 4, s21, b3.2.1]; (first | bv_bits_goal | plumb_bv_bits_all),
           by rw [runLaneRom_add _ _ 21 5, s21]; exact b3.2.2.1⟩

  let r5 := BitVec.extractLsb' 0 7 r4 ++ 0#1
  have b4 := ws2812_bit_step b r4 4#8 (BitVec.extractLsb' 7 1 r3)
  have s33 : runLaneRom (ws2812Rom b) {} 33 =
      { pc := 3#6, r0 := r5, r1 := 3#8, outPin := 0#4, outOe := 1#4, carry := BitVec.extractLsb' 7 1 r4 } := by
    rw [runLaneRom_add _ _ 27 6, s27, b4.2.2.2]; simp [show (4#8 - 1#8 : BitVec 8) = 3#8 by decide, r5]
  have w4 : BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 28).outPin = 1#1 ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 31).outPin = BitVec.extractLsb' 3 1 b ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 32).outPin = 0#1 := by
    exact ⟨by rw [runLaneRom_add _ _ 27 1, s27]; exact b4.1,
           by rw [runLaneRom_add _ _ 27 4, s27, b4.2.1]; (first | bv_bits_goal | plumb_bv_bits_all),
           by rw [runLaneRom_add _ _ 27 5, s27]; exact b4.2.2.1⟩

  let r6 := BitVec.extractLsb' 0 7 r5 ++ 0#1
  have b5 := ws2812_bit_step b r5 3#8 (BitVec.extractLsb' 7 1 r4)
  have s39 : runLaneRom (ws2812Rom b) {} 39 =
      { pc := 3#6, r0 := r6, r1 := 2#8, outPin := 0#4, outOe := 1#4, carry := BitVec.extractLsb' 7 1 r5 } := by
    rw [runLaneRom_add _ _ 33 6, s33, b5.2.2.2]; simp [show (3#8 - 1#8 : BitVec 8) = 2#8 by decide, r6]
  have w5 : BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 34).outPin = 1#1 ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 37).outPin = BitVec.extractLsb' 2 1 b ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 38).outPin = 0#1 := by
    exact ⟨by rw [runLaneRom_add _ _ 33 1, s33]; exact b5.1,
           by rw [runLaneRom_add _ _ 33 4, s33, b5.2.1]; (first | bv_bits_goal | plumb_bv_bits_all),
           by rw [runLaneRom_add _ _ 33 5, s33]; exact b5.2.2.1⟩

  let r7 := BitVec.extractLsb' 0 7 r6 ++ 0#1
  have b6 := ws2812_bit_step b r6 2#8 (BitVec.extractLsb' 7 1 r5)
  have s45 : runLaneRom (ws2812Rom b) {} 45 =
      { pc := 3#6, r0 := r7, r1 := 1#8, outPin := 0#4, outOe := 1#4, carry := BitVec.extractLsb' 7 1 r6 } := by
    rw [runLaneRom_add _ _ 39 6, s39, b6.2.2.2]; simp [show (2#8 - 1#8 : BitVec 8) = 1#8 by decide, r7]
  have w6 : BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 40).outPin = 1#1 ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 43).outPin = BitVec.extractLsb' 1 1 b ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 44).outPin = 0#1 := by
    exact ⟨by rw [runLaneRom_add _ _ 39 1, s39]; exact b6.1,
           by rw [runLaneRom_add _ _ 39 4, s39, b6.2.1]; (first | bv_bits_goal | plumb_bv_bits_all),
           by rw [runLaneRom_add _ _ 39 5, s39]; exact b6.2.2.1⟩

  have b7 := ws2812_bit_step b r7 1#8 (BitVec.extractLsb' 7 1 r6)
  have w7 : BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 46).outPin = 1#1 ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 49).outPin = BitVec.extractLsb' 0 1 b ∧
            BitVec.extractLsb' 0 1 (runLaneRom (ws2812Rom b) {} 50).outPin = 0#1 := by
    exact ⟨by rw [runLaneRom_add _ _ 45 1, s45]; exact b7.1,
           by rw [runLaneRom_add _ _ 45 4, s45, b7.2.1]; (first | bv_bits_goal | plumb_bv_bits_all),
           by rw [runLaneRom_add _ _ 45 5, s45]; exact b7.2.2.1⟩

  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩

end Plumb.Proofs
