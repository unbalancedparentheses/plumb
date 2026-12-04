import Std.Tactic.BVDecide
import Plumb.Proofs.RtlFirmware
import Plumb.Proofs.BitLemmas

/-!
# From power-on reset to the UART frame on the pins (`Plumb.Proofs.BootToPins`)

`Plumb.Proofs.RtlFirmware.rtl_uartTx_frame` starts from a chip that already has `uart_tx` loaded
and lane 0 at its loop head. This file closes the gap from the RTL's reset state:

* **Host frames.** `frameIns w` is the exact `(ui_in, uio_in)` sequence the host sends for one
  32-bit command word `w` (64 cycles, `ui_in[7] = 1`, SCLK on `ui_in[6]`, MOSI on `ui_in[5]`, MSB
  first, as `encode_spi_word_cycles` in `firmware/rp2350_loader.py`). `frame_step`: for every `w`,
  between frames, those 64 cycles apply `applyHostCmd` with exactly `w` plus the `0x5` FIFO push,
  and change nothing else (`hostCmdEffect`). The proof is symbolic in `w`: two per-bit lemmas and
  a bit-by-bit kernel check (`bv_bits_all`) that the shift register reassembles `w`.
* **Any program.** `load_program` characterizes all four instruction memories and the rest of the
  chip after loading up to 64 words into any lane. `rtl_load_program` lifts that state from reset
  to `PlumbCore`. Each instruction takes 64 configuration cycles.
* **The UART load.** `uartTx_load`: from the reset state `{}`, the 17 frames of `uartTxLoadStream b`
  (`uart_tx` into lane 0, `b` into FIFO 0, soft reset, lane enable `0b0001`; 1088 cycles) leave the
  chip with the program loaded, lane 0 enabled, `b` alone in FIFO 0, and everything else (all
  lanes, the codec, both crossbars, streaming) at reset. Lanes do not step in configuration mode.
* **Boot.** `chip_uartTx_boot`: 6 run-mode cycles bring lane 0 to its loop head; the boot code
  never issues `HOST_RX`, so the byte stays at the head of FIFO 0. The byte is pushed in
  configuration mode, before the lanes start; no live streaming (`0x8`) is involved.
* **Headline.** `rtl_uartTx_from_reset`: from `initDesignState plumbDesign`, on the stream
  `uartTxLoadStream b ++ run` (`run` arbitrary with `ui_in[7] = 0`), bit 0 of the RTL's `uo_out`
  on cycle `1094 + t` is `uartTxWave b t` for every `t ≤ 85`.
-/

namespace Plumb.Proofs.BootToPins

open LambdaHDL Plumb.Spec Plumb.RTL Plumb.Firmware Plumb.Proofs Plumb.Proofs.Chip
  Plumb.Proofs.RtlFirmware

/-- One configuration-mode `ui_in` byte: `ui_in[7] = 1` (`cfg_mode`), `ui_in[6] = sclk`,
    `ui_in[5] = mosi`, the rest 0. -/
noncomputable def cfgIn (sclk : Bool) (mosi : BitVec 1) : BitVec 8 :=
  1#1 ++ (if sclk then 1#1 else 0#1) ++ mosi ++ 0#5

theorem cfgIn_mode (s : Bool) (m : BitVec 1) : (BitVec.extractLsb' 7 1 (cfgIn s m) == 1#1) = true := by
  cases s <;> simp only [cfgIn] <;> plumb_bv_bits_all

theorem cfgIn_sclk (s : Bool) (m : BitVec 1) : (BitVec.extractLsb' 6 1 (cfgIn s m) == 1#1) = s := by
  cases s <;> simp only [cfgIn] <;> plumb_bv_bits_all

theorem cfgIn_mosi (s : Bool) (m : BitVec 1) : BitVec.extractLsb' 5 1 (cfgIn s m) = m := by
  cases s <;> simp only [cfgIn] <;> plumb_bv_bits_all

/-- The SPI loader's bookkeeping registers, overwritten. -/
noncomputable def setCfg (st : ChipState) (p : Bool) (sh : BitVec 32) (c : BitVec 5) : ChipState :=
  { st with cfgPrevClk := p, cfgShift := sh, cfgBitCnt := c }

theorem stepRxFifo_idle (f : RxFifoState) (d : BitVec 8) : stepRxFifo f false d false = f := by
  cases f; simp [stepRxFifo]

/-- One bit of a frame that is not the last: two cycles, SCLK low then high. Only the loader's
    shift register, bit counter and previous-SCLK register change. -/
theorem bit_step (st : ChipState) (m : BitVec 1) (h : (st.cfgBitCnt == 31#5) = false) :
    specRun st [(cfgIn false m, 0#8), (cfgIn true m, 0#8)] =
      setCfg st true (BitVec.extractLsb' 0 31 st.cfgShift ++ m) (st.cfgBitCnt + 1#5) := by
  simp only [specRun, stepChip, cfgIn_mode, cfgIn_sclk, cfgIn_mosi, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.and_false, Bool.false_and,
    stepRxFifo_idle, Bool.and_true, Bool.not_false, h]
  rfl


/-- The effect of one complete 32-bit host frame carrying word `w`: `applyHostCmd` with `w`, the
    `0x5` push into the addressed FIFO (`applyHostCmd` leaves `0x5` to the FIFOs), and the loader
    registers back to their between-frames values. Nothing else changes. -/
noncomputable def hostCmdEffect (st : ChipState) (w : BitVec 32) : ChipState :=
  let push := BitVec.extractLsb' 28 4 w == 0x5#4
  let lane := BitVec.extractLsb' 24 2 w
  let d := BitVec.extractLsb' 0 8 w
  { applyHostCmd st w with
    fifo0 := stepRxFifo st.fifo0 (push && lane == 0#2) d false
    fifo1 := stepRxFifo st.fifo1 (push && lane == 1#2) d false
    fifo2 := stepRxFifo st.fifo2 (push && lane == 2#2) d false
    fifo3 := stepRxFifo st.fifo3 (push && lane == 3#2) d false
    cfgPrevClk := true, cfgShift := 0#32, cfgBitCnt := 0#5 }

theorem applyHostCmd_setCfg (st : ChipState) (p : Bool) (sh : BitVec 32) (c : BitVec 5)
    (w : BitVec 32) : applyHostCmd (setCfg st p sh c) w = setCfg (applyHostCmd st w) p sh c := by
  unfold applyHostCmd setCfg
  simp only []
  repeat' split
  all_goals rfl

/-- The last bit of a frame: the word is complete and is applied. -/
theorem last_bit_step (st : ChipState) (m : BitVec 1) (h : st.cfgBitCnt = 31#5) :
    specRun st [(cfgIn false m, 0#8), (cfgIn true m, 0#8)] =
      hostCmdEffect st (BitVec.extractLsb' 0 31 st.cfgShift ++ m) := by
  simp only [specRun, stepChip, cfgIn_mode, cfgIn_sclk, cfgIn_mosi, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.and_false, Bool.false_and,
    stepRxFifo_idle, Bool.and_true, Bool.not_false, h, Bool.true_and, beq_self_eq_true]
  have e := applyHostCmd_setCfg st false st.cfgShift 31#5 (BitVec.extractLsb' 0 31 st.cfgShift ++ m)
  simp only [setCfg] at e
  rw [e]
  rfl

/-- The `ui_in` cycles that shift a list of bits, MSB first, two cycles per bit. -/
noncomputable def bitsIns : List (BitVec 1) → List (BitVec 8 × BitVec 8)
  | [] => []
  | m :: ms => (cfgIn false m, 0#8) :: (cfgIn true m, 0#8) :: bitsIns ms

/-- The shift register after shifting in `ms`. -/
noncomputable def pushBits (sh : BitVec 32) (ms : List (BitVec 1)) : BitVec 32 :=
  ms.foldl (fun acc m => BitVec.extractLsb' 0 31 acc ++ m) sh

theorem specRun_append (s : ChipState) (a b : List (BitVec 8 × BitVec 8)) :
    specRun s (a ++ b) = specRun (specRun s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih => obtain ⟨u, v⟩ := x; exact ih _

theorem specRun_cons2 (s : ChipState) (x y : BitVec 8 × BitVec 8) (l : List (BitVec 8 × BitVec 8)) :
    specRun s (x :: y :: l) = specRun (specRun s [x, y]) l := specRun_append s [x, y] l

theorem setCfg_setCfg (st : ChipState) (p p' : Bool) (sh sh' : BitVec 32) (c c' : BitVec 5) :
    setCfg (setCfg st p sh c) p' sh' c' = setCfg st p' sh' c' := rfl

theorem ofNat_succ5 (c : Nat) : BitVec.ofNat 5 c + 1#5 = BitVec.ofNat 5 (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

theorem ofNat5_ne31 (c : Nat) (hc : c < 31) : (BitVec.ofNat 5 c == 31#5) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have := congrArg BitVec.toNat h
  simp at this; omega

/-- Shifting a non-final run of bits: counter advances, shift register accumulates. -/
theorem bits_step (ms : List (BitVec 1)) (m : BitVec 1) (st : ChipState) (sh : BitVec 32) (p : Bool)
    (c : Nat) (hc : c + ms.length < 31) :
    specRun (setCfg st p sh (BitVec.ofNat 5 c)) (bitsIns (m :: ms)) =
      setCfg st true (pushBits sh (m :: ms)) (BitVec.ofNat 5 (c + ms.length + 1)) := by
  induction ms generalizing m sh p c with
  | nil =>
    rw [bitsIns, bitsIns, bit_step _ _ (ofNat5_ne31 c (by simpa using hc))]
    simp only [setCfg_setCfg]
    show setCfg st true (BitVec.extractLsb' 0 31 sh ++ m) (BitVec.ofNat 5 c + 1#5) = _
    rw [ofNat_succ5]
    rfl
  | cons m' ms ih =>
    simp only [List.length_cons] at hc
    rw [bitsIns, specRun_cons2, bit_step _ _ (ofNat5_ne31 c (by omega))]
    simp only [setCfg_setCfg]
    rw [show (setCfg st p sh (BitVec.ofNat 5 c)).cfgBitCnt = BitVec.ofNat 5 c from rfl, ofNat_succ5,
      ih m' _ true (c + 1) (by omega)]
    rw [show c + 1 + ms.length + 1 = c + (m' :: ms).length + 1 by simp; omega]
    rfl

-- ============================================================================
-- One host frame
-- ============================================================================

/-- Bits 31 .. 1 of `w`, MSB first. -/
noncomputable def hiBits (w : BitVec 32) : List (BitVec 1) :=
  BitVec.extractLsb' 31 1 w :: List.ofFn (fun i : Fin 30 => BitVec.extractLsb' (30 - i.val) 1 w)

/-- The 32 bits of `w`, MSB first, as the host shifts them. -/
noncomputable def wordBits (w : BitVec 32) : List (BitVec 1) := hiBits w ++ [BitVec.extractLsb' 0 1 w]

/-- **The host's frame for one 32-bit command word**: 64 cycles, two per bit (SCLK low, then
    SCLK high), MSB first, with `ui_in[7] = 1` throughout and `uio_in = 0`. This is
    `encode_spi_word_cycles` in `firmware/rp2350_loader.py`. -/
noncomputable def frameIns (w : BitVec 32) : List (BitVec 8 × BitVec 8) := bitsIns (wordBits w)

theorem bitsIns_append (a b : List (BitVec 1)) : bitsIns (a ++ b) = bitsIns a ++ bitsIns b := by
  induction a with
  | nil => rfl
  | cons m a ih => simp [bitsIns, ih]

theorem frameIns_length (w : BitVec 32) : (frameIns w).length = 64 := by
  have : ∀ l, (bitsIns l).length = 2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons m l ih => simp [bitsIns, ih]; omega
  simp [frameIns, this, wordBits, hiBits]

theorem pushBits_hiBits (w : BitVec 32) :
    BitVec.extractLsb' 0 31 (pushBits 0#32 (hiBits w)) ++ BitVec.extractLsb' 0 1 w = w := by
  simp only [pushBits, hiBits, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil,
    Fin.val_zero, Fin.val_succ]
  plumb_bv_bits_all

theorem hostCmdEffect_setCfg (st : ChipState) (p : Bool) (sh : BitVec 32) (c : BitVec 5)
    (w : BitVec 32) : hostCmdEffect (setCfg st p sh c) w = hostCmdEffect st w := by
  unfold hostCmdEffect
  rw [applyHostCmd_setCfg]
  rfl

/-- **One SPI frame.** Between frames (bit counter and shift register 0), the 64 cycles of
    `frameIns w` take the chip to `hostCmdEffect st w`: `applyHostCmd` with exactly `w`, plus the
    `0x5` FIFO push, and nothing else. For every word `w`. -/
theorem frame_step (st : ChipState) (w : BitVec 32) (hc : st.cfgBitCnt = 0#5)
    (hs : st.cfgShift = 0#32) : specRun st (frameIns w) = hostCmdEffect st w := by
  have hst : st = setCfg st st.cfgPrevClk 0#32 (BitVec.ofNat 5 0) := by
    cases st; simp_all [setCfg]
  rw [frameIns, wordBits, bitsIns_append, specRun_append, hst, hiBits, bits_step _ _ _ _ _ 0
    (by simp), ← hiBits]
  rw [show bitsIns [BitVec.extractLsb' 0 1 w] = [(cfgIn false (BitVec.extractLsb' 0 1 w), 0#8),
    (cfgIn true (BitVec.extractLsb' 0 1 w), 0#8)] from rfl, last_bit_step _ _ (by rfl)]
  rw [hostCmdEffect_setCfg]
  show hostCmdEffect st
    (BitVec.extractLsb' 0 31 (pushBits 0#32 (hiBits w)) ++ BitVec.extractLsb' 0 1 w) = _
  rw [pushBits_hiBits, hostCmdEffect_setCfg]

theorem hostCmdEffect_cfg (st : ChipState) (w : BitVec 32) :
    (hostCmdEffect st w).cfgBitCnt = 0#5 ∧ (hostCmdEffect st w).cfgShift = 0#32 := ⟨rfl, rfl⟩

/-- A sequence of frames applies their words in order. -/
theorem frames_step (ws : List (BitVec 32)) (st : ChipState) (hc : st.cfgBitCnt = 0#5)
    (hs : st.cfgShift = 0#32) : specRun st (ws.flatMap frameIns) = ws.foldl hostCmdEffect st := by
  induction ws generalizing st with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, specRun_append, frame_step st w hc hs, List.foldl_cons]
    exact ih _ rfl rfl

-- ============================================================================
-- The 10BASE-T serializer through configuration frames
-- ============================================================================

theorem specRunEth_append (S : ChipStateEth) (a b : List (BitVec 8 × BitVec 8)) :
    specRunEth S (a ++ b) = specRunEth (specRunEth S a) b := by
  induction a generalizing S with
  | nil => rfl
  | cons x a ih => obtain ⟨u, v⟩ := x; exact ih _

/-- The serializer at its reset value stays there unless SPI command `0x9` commits. -/
theorem ethTxStep_zero (run c : Bool) (d : BitVec 18) (sr : Bool) (le v : BitVec 4)
    (d0 d1 d2 d3 : BitVec 8) (hc : c = false) : ethTxStep 0#83 run c d sr le v d0 d1 d2 d3 = 0#83 := by
  subst hc
  simp only [ethTxStep, Bool.false_eq_true, ↓reduceIte, BitVec.reduceExtractLsb', BitVec.reduceBEq,
    Bool.not_false, Bool.or_true, BitVec.reduceAppend]

/-- One bit of a configuration frame (two cycles) leaves a serializer at reset at reset, unless it
    is the last bit of a word whose command is `0x9`. -/
theorem eth_pair (S : ChipStateEth) (m : BitVec 1) (hz : S.eth = 0#83)
    (h : (S.chip.cfgBitCnt == 31#5 &&
      BitVec.extractLsb' 28 4 (BitVec.extractLsb' 0 31 S.chip.cfgShift ++ m) == 9#4) = false) :
    (specRunEth S [(cfgIn false m, 0#8), (cfgIn true m, 0#8)]).eth = 0#83 := by
  obtain ⟨st, e⟩ := S
  simp only at hz h
  subst hz
  simp only [specRunEth, stepChipEth, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ethTxNext]
  rw [ethTxStep_zero _ _ _ _ _ _ _ _ _ _ (by simp [cfgIn_mode, cfgIn_sclk])]
  apply ethTxStep_zero
  simp only [stepChip, cfgIn_mode, cfgIn_sclk, cfgIn_mosi, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Bool.true_or, Bool.and_false, Bool.false_and, Bool.and_true, Bool.not_false,
    Bool.true_and]
  simpa using h

theorem eth_bits (ms : List (BitVec 1)) : ∀ (S : ChipStateEth) (st : ChipState) (p : Bool)
    (sh : BitVec 32) (c : Nat), S.chip = setCfg st p sh (BitVec.ofNat 5 c) → c + ms.length ≤ 31 →
    S.eth = 0#83 → (specRunEth S (bitsIns ms)).eth = 0#83 := by
  induction ms with
  | nil => intro S _ _ _ _ _ _ hz; exact hz
  | cons m ms ih =>
    intro S st p sh c hS hc hz
    simp only [List.length_cons] at hc
    rw [bitsIns, show ∀ (x y : BitVec 8 × BitVec 8) l, x :: y :: l = [x, y] ++ l from fun _ _ _ => rfl,
      specRunEth_append]
    have hcnt : (S.chip.cfgBitCnt == 31#5) = false := by
      rw [hS]; exact ofNat5_ne31 c (by omega)
    refine ih _ st true (BitVec.extractLsb' 0 31 sh ++ m) (c + 1) ?_ (by omega)
      (eth_pair S m hz (by rw [hcnt, Bool.false_and]))
    rw [specRunEth_chip, hS, bit_step _ _ (ofNat5_ne31 c (by omega))]
    simp only [setCfg_setCfg]
    rw [show (setCfg st p sh (BitVec.ofNat 5 c)).cfgBitCnt = BitVec.ofNat 5 c from rfl, ofNat_succ5]
    rfl

/-- **One configuration frame.** Between frames, a word whose command is not `0x9` leaves a
    serializer at its reset value there. -/
theorem eth_frame (S : ChipStateEth) (w : BitVec 32) (hc : S.chip.cfgBitCnt = 0#5)
    (hs : S.chip.cfgShift = 0#32) (hz : S.eth = 0#83)
    (hw : (BitVec.extractLsb' 28 4 w == 9#4) = false) :
    (specRunEth S (frameIns w)).eth = 0#83 := by
  have hst : S.chip = setCfg S.chip S.chip.cfgPrevClk 0#32 (BitVec.ofNat 5 0) := by
    obtain ⟨st, e⟩ := S; cases st; simp_all [setCfg]
  rw [frameIns, wordBits, bitsIns_append, specRunEth_append]
  have h1 := eth_bits (hiBits w) S S.chip S.chip.cfgPrevClk 0#32 0 hst (by simp [hiBits]) hz
  have h2 : (specRunEth S (bitsIns (hiBits w))).chip =
      setCfg S.chip true (pushBits 0#32 (hiBits w)) (BitVec.ofNat 5 31) := by
    rw [specRunEth_chip, hst, hiBits, bits_step _ _ _ _ _ 0 (by simp), ← hiBits]
    rfl
  refine eth_pair _ _ h1 ?_
  rw [h2]
  show ((BitVec.ofNat 5 31 == 31#5) &&
    BitVec.extractLsb' 28 4 (BitVec.extractLsb' 0 31 (pushBits 0#32 (hiBits w)) ++
      BitVec.extractLsb' 0 1 w) == 9#4) = false
  rw [pushBits_hiBits, hw, Bool.and_false]

/-- A sequence of frames, none with command `0x9`, leaves a serializer at reset at reset. -/
theorem eth_frames (ws : List (BitVec 32)) (S : ChipStateEth) (hc : S.chip.cfgBitCnt = 0#5)
    (hs : S.chip.cfgShift = 0#32) (hz : S.eth = 0#83)
    (hw : ∀ w ∈ ws, (BitVec.extractLsb' 28 4 w == 9#4) = false) :
    (specRunEth S (ws.flatMap frameIns)).eth = 0#83 := by
  induction ws generalizing S with
  | nil => exact hz
  | cons w ws ih =>
    rw [List.flatMap_cons, specRunEth_append]
    have hchip : (specRunEth S (frameIns w)).chip = hostCmdEffect S.chip w := by
      rw [specRunEth_chip, frame_step _ w hc hs]
    exact ih _ (by rw [hchip]; rfl) (by rw [hchip]; rfl)
      (eth_frame S w hc hs hz (hw w (by simp))) (fun w' hw' => hw w' (by simp [hw']))

-- ============================================================================
-- Host command words (`firmware/rp2350_loader.py`, docs/ISA.md "host SPI protocol")
-- ============================================================================

/-- `0x1`: write `inst` to address `addr` of lane `lane`'s instruction memory. -/
noncomputable def imemCmd (lane : BitVec 2) (addr : BitVec 6) (inst : BitVec 16) : BitVec 32 :=
  0x1#4 ++ 0#2 ++ lane ++ 0#2 ++ addr ++ inst
/-- `0x2`: lane enable mask. -/
noncomputable def laneEnCmd (mask : BitVec 4) : BitVec 32 := 0x2#4 ++ 0#24 ++ mask
/-- `0x3`: output crossbar, physical output `phys` driven by logical source `src`. -/
noncomputable def outXbarCmd (phys src : BitVec 4) : BitVec 32 := 0x3#4 ++ 0#8 ++ phys ++ 0#12 ++ src
/-- `0x4`: input crossbar, logical input `log` reads physical source `src`. -/
noncomputable def inXbarCmd (log src : BitVec 4) : BitVec 32 := 0x4#4 ++ 0#8 ++ log ++ 0#12 ++ src
/-- `0x5`: push byte `b` into lane `lane`'s host RX FIFO. -/
noncomputable def hostRxCmd (lane : BitVec 2) (b : BitVec 8) : BitVec 32 :=
  0x5#4 ++ 0#2 ++ lane ++ 0#16 ++ b
/-- `0x6`: soft reset of the lanes and the codec. -/
noncomputable def softResetCmd : BitVec 32 := 0x6#4 ++ 0#28
/-- `0x7`: readback lane select. -/
noncomputable def readbackCmd (lane : BitVec 2) : BitVec 32 := 0x7#4 ++ 0#26 ++ lane
/-- `0x8`: live streaming enable. -/
noncomputable def streamEnCmd (en : Bool) : BitVec 32 := 0x8#4 ++ 0#27 ++ (if en then 1#1 else 0#1)

/-- `load_program`: one `0x1` word per instruction, address `0, 1, 2, ...`. -/
noncomputable def loadProgramWords (lane : BitVec 2) (prog : List (BitVec 16)) : List (BitVec 32) :=
  prog.mapIdx (fun a inst => imemCmd lane (BitVec.ofNat 6 a) inst)

/-- Address-by-address specification of a program load. A shorter reload keeps the old tail. -/
def programImage (old : IMem) (prog : List (BitVec 16)) : IMem :=
  Array.ofFn (fun i : Fin old.size => prog.getD i.val old[i.val])

private theorem programImage_nil (old : IMem) : programImage old [] = old := by
  simp [programImage]

private theorem write_programImage (old : IMem) (prog : List (BitVec 16)) (word : BitVec 16)
    (haddr : prog.length < 64) :
    writeIMem (programImage old prog) (BitVec.ofNat 6 prog.length) word =
      programImage old (prog ++ [word]) := by
  have ha : (BitVec.ofNat 6 prog.length).toNat = prog.length :=
    Nat.mod_eq_of_lt haddr
  simp only [writeIMem, ha, programImage, Array.size_ofFn]
  split <;> rename_i h
  all_goals
    apply Array.ext (by simp)
    intro i hi hj
    have hiOld : i < old.size := by simpa only [Array.size_ofFn] using hj
    simp only [Array.getElem_set, Array.getElem_ofFn, List.getD_eq_getElem?_getD]
    by_cases hlt : i < prog.length
    · simp [List.getElem?_append_left hlt, Ne.symm (Nat.ne_of_lt hlt)]
    · by_cases heq : i = prog.length
      · subst i
        simp_all
      · have hend : (prog ++ [word]).length ≤ i := by simp; omega
        simp [List.getElem?_eq_none (by omega : prog.length ≤ i), List.getElem?_eq_none hend,
          Ne.symm heq]

/-- Full state after the program's SPI frames. A nonempty load ends with SCLK high. -/
def programLoaded (st : ChipState) (lane : BitVec 2) (prog : List (BitVec 16)) : ChipState :=
  { st with
    imem0 := if lane == 0#2 then programImage st.imem0 prog else st.imem0
    imem1 := if lane == 1#2 then programImage st.imem1 prog else st.imem1
    imem2 := if lane == 2#2 then programImage st.imem2 prog else st.imem2
    imem3 := if lane == 3#2 then programImage st.imem3 prog else st.imem3
    ck0 := if lane == 0#2 then ckFeed st.ck0 0 prog else st.ck0
    ck1 := if lane == 1#2 then ckFeed st.ck1 0 prog else st.ck1
    ck2 := if lane == 2#2 then ckFeed st.ck2 0 prog else st.ck2
    ck3 := if lane == 3#2 then ckFeed st.ck3 0 prog else st.ck3
    laneEn := if prog.isEmpty then st.laneEn else st.laneEn &&& ~~~(laneBit lane)
    cfgPrevClk := st.cfgPrevClk || !prog.isEmpty }

private theorem hostCmdEffect_imem (st : ChipState) (lane : BitVec 2) (addr : BitVec 6)
    (word : BitVec 16) :
    hostCmdEffect st (imemCmd lane addr word) =
      { st with
        imem0 := if lane == 0#2 then writeIMem st.imem0 addr word else st.imem0
        imem1 := if lane == 1#2 then writeIMem st.imem1 addr word else st.imem1
        imem2 := if lane == 2#2 then writeIMem st.imem2 addr word else st.imem2
        imem3 := if lane == 3#2 then writeIMem st.imem3 addr word else st.imem3
        ck0 := if lane == 0#2 then ckStep st.ck0 addr word else st.ck0
        ck1 := if lane == 1#2 then ckStep st.ck1 addr word else st.ck1
        ck2 := if lane == 2#2 then ckStep st.ck2 addr word else st.ck2
        ck3 := if lane == 3#2 then ckStep st.ck3 addr word else st.ck3
        laneEn := st.laneEn &&& ~~~(laneBit lane)
        cfgPrevClk := true, cfgShift := 0#32, cfgBitCnt := 0#5 } := by
  let w := imemCmd lane addr word
  have decode : BitVec.extractLsb' 28 4 w = 1#4 ∧ BitVec.extractLsb' 24 2 w = lane ∧
      BitVec.extractLsb' 16 6 w = addr ∧ BitVec.extractLsb' 0 16 w = word := by
    dsimp [w, imemCmd]; plumb_bv_bits_all
  obtain ⟨hop, hl, ha, hw⟩ := decode
  change hostCmdEffect st w = _
  simp [hostCmdEffect, applyHostCmd, hop, hl, ha, hw, stepRxFifo_idle]

private theorem loadProgram_fold (st : ChipState) (lane : BitVec 2) (prog : List (BitVec 16))
    (hlen : prog.length ≤ 64) (hc : st.cfgBitCnt = 0#5) (hs : st.cfgShift = 0#32) :
    (loadProgramWords lane prog).foldl hostCmdEffect st = programLoaded st lane prog := by
  suffices h : ∀ rev : List (BitVec 16), rev.reverse.length ≤ 64 →
      (loadProgramWords lane rev.reverse).foldl hostCmdEffect st = programLoaded st lane rev.reverse by
    simpa using h prog.reverse (by simpa using hlen)
  intro rev
  induction rev with
  | nil => simp [loadProgramWords, programLoaded, programImage_nil, ckFeed]
  | cons word rest ih =>
    rw [List.reverse_cons]
    intro hfit
    have ha : rest.reverse.length < 64 := by
      simp only [List.length_append, List.length_singleton] at hfit
      omega
    simp only [loadProgramWords, List.mapIdx_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← loadProgramWords, ih (by omega), hostCmdEffect_imem]
    have lanes : lane = 0#2 ∨ lane = 1#2 ∨ lane = 2#2 ∨ lane = 3#2 := by bv_omega
    have hL : ∀ (b : Bool) (L m : BitVec 4), (if b then L else L &&& ~~~m) &&& ~~~m = L &&& ~~~m := by
      intro b L m; cases b <;> simp [and_not_idem]
    rcases lanes with rfl | rfl | rfl | rfl <;>
      simp only [programLoaded, hL] <;>
      simp [hc, hs, ckFeed_snoc] <;> simpa using write_programImage _ _ word ha

/-- Each instruction occupies one 64-cycle SPI frame. -/
theorem loadProgram_cycles (lane : BitVec 2) (prog : List (BitVec 16)) :
    ((loadProgramWords lane prog).flatMap frameIns).length = 64 * prog.length := by
  simp [loadProgramWords, frameIns_length, List.map_const', Nat.mul_comm]

/-- From any SPI frame boundary, the configuration pin sequence loads a program of up to 64
    words into the selected lane, including a full 64-word image and the empty sequence. -/
theorem load_program (st : ChipState) (lane : BitVec 2) (prog : List (BitVec 16))
    (hlen : prog.length ≤ 64) (hc : st.cfgBitCnt = 0#5) (hs : st.cfgShift = 0#32) :
    specRun st ((loadProgramWords lane prog).flatMap frameIns) = programLoaded st lane prog := by
  rw [frames_step _ _ hc hs, loadProgram_fold st lane prog hlen hc hs]

/-- The reset memory image is the same zero-padded ROM used by the firmware proofs. -/
theorem programImage_reset (prog : List (BitVec 16)) :
    programImage emptyIMem prog = Array.ofFn (fun i : Fin 64 => romOf prog (BitVec.ofNat 6 i.val)) := by
  apply Array.ext (by simp [programImage, emptyIMem])
  intro i hi hj
  simp [programImage, emptyIMem, romOf]

/-- From reset the RTL reaches the state corresponding to the specified program image. -/
theorem rtl_load_program (lane : BitVec 2) (prog : List (BitVec 16)) (hlen : prog.length ≤ 64) :
    Rel (programLoaded {} lane prog)
      (rtlRun (initDesignState plumbDesign) ((loadProgramWords lane prog).flatMap frameIns)) := by
  rw [← load_program {} lane prog hlen rfl rfl]
  have h := (chip_refines ((loadProgramWords lane prog).flatMap frameIns)).chip
  rw [specRunEth_chip] at h
  exact h

/-- **The words the host sends to start `uart_tx` on lane 0 with byte `b` queued**: the program
    (`load_program(0, uart_tx)`), the byte for FIFO 0, then `start_lanes(0b0001)` (soft reset,
    lane enable). -/
noncomputable def uartTxLoadWords (b : BitVec 8) : List (BitVec 32) :=
  loadProgramWords 0#2 uartTx ++ [hostRxCmd 0#2 b, softResetCmd, laneEnCmd 1#4]

/-- **The host's configuration-mode input stream** for `uartTxLoadWords b`: 17 frames of 64
    cycles, `ui_in[7] = 1` throughout. -/
noncomputable def uartTxLoadStream (b : BitVec 8) : List (BitVec 8 × BitVec 8) :=
  (uartTxLoadWords b).flatMap frameIns

theorem uartTxLoadStream_length (b : BitVec 8) : (uartTxLoadStream b).length = 1088 := by
  simp [uartTxLoadStream, uartTxLoadWords, loadProgramWords, frameIns_length, uartTx_words]

/-- Instruction memory 0 with `uart_tx` loaded. -/
noncomputable def uartTxImem : IMem := Array.ofFn (fun i : Fin 64 => romOf uartTx (BitVec.ofNat 6 i.val))

/-- The checker state of lane 0 after `uart_tx` is loaded. -/
def uartTxCk : CkState := ckFeed {} 0 uartTx

theorem uartTxCk_verified : ckVerified uartTxCk = true := by decide

theorem load_program_state :
    (loadProgramWords 0#2 uartTx).foldl hostCmdEffect {} =
      { ({} : ChipState) with imem0 := uartTxImem, ck0 := uartTxCk, cfgPrevClk := true } := by
  rw [loadProgram_fold _ _ _ (by decide) rfl rfl]
  simp only [programLoaded, programImage_reset, uartTxImem, uartTxCk,
    show uartTx.isEmpty = false from rfl]
  simp

theorem hostRxCmd_decode (l : BitVec 2) (b : BitVec 8) :
    BitVec.extractLsb' 28 4 (hostRxCmd l b) = 0x5#4 ∧ BitVec.extractLsb' 24 2 (hostRxCmd l b) = l ∧
    BitVec.extractLsb' 0 8 (hostRxCmd l b) = b := by
  simp only [hostRxCmd]; refine ⟨?_, ?_, ?_⟩ <;> plumb_bv_bits_all

/-- The `0x5` frame pushes `b` into FIFO 0 and changes nothing else. -/
theorem hostCmdEffect_hostRx0 (st : ChipState) (b : BitVec 8) :
    hostCmdEffect st (hostRxCmd 0#2 b) =
      { st with fifo0 := stepRxFifo st.fifo0 true b false,
                cfgPrevClk := true, cfgShift := 0#32, cfgBitCnt := 0#5 } := by
  obtain ⟨h1, h2, h3⟩ := hostRxCmd_decode 0#2 b
  unfold hostCmdEffect applyHostCmd
  simp only [h1, h2, h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
    stepRxFifo_idle, beq_self_eq_true]

theorem hostCmdEffect_softReset (st : ChipState) :
    hostCmdEffect st softResetCmd =
      { st with lane0 := {}, lane1 := {}, lane2 := {}, lane3 := {}, codec := {},
                cfgPrevClk := true, cfgShift := 0#32, cfgBitCnt := 0#5 } := by
  unfold hostCmdEffect applyHostCmd softResetCmd
  simp only [BitVec.reduceAppend, BitVec.reduceExtractLsb', BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte, Bool.false_and, stepRxFifo_idle]

theorem hostCmdEffect_laneEn (st : ChipState) (mask : BitVec 4) :
    hostCmdEffect st (laneEnCmd mask) =
      { st with laneEn := mask &&& allowMask st, cfgPrevClk := true, cfgShift := 0#32, cfgBitCnt := 0#5 } := by
  have h1 : BitVec.extractLsb' 28 4 (laneEnCmd mask) = 0x2#4 := by simp only [laneEnCmd]; plumb_bv_bits_all
  have h2 : BitVec.extractLsb' 0 4 (laneEnCmd mask) = mask := by simp only [laneEnCmd]; plumb_bv_bits_all
  unfold hostCmdEffect applyHostCmd
  simp only [h1, h2, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
    stepRxFifo_idle]

/-- With lane 0 allowed, enable mask `0b0001` enables exactly lane 0. -/
theorem allow_lane0 (st : ChipState) (h0 : ckAllow st.ck0 st.lane0.pc st.bypass = true) :
    1#4 &&& allowMask st = 1#4 := by
  unfold allowMask; rw [h0]; exact one_and_allow _ _ _

/-- FIFO 0 holding exactly the byte `b`. -/
def fifoWith (b : BitVec 8) : RxFifoState := { buf0 := b, wrPtr := 1#2, cnt := 1#3 }

/-- The chip at the end of the load stream. -/
noncomputable def uartTxLoaded (b : BitVec 8) : ChipState :=
  { ({} : ChipState) with
    imem0 := uartTxImem, ck0 := uartTxCk, laneEn := 1#4, fifo0 := fifoWith b, cfgPrevClk := true }

/-- **The load.** From the reset state `{}`, the 1088 cycles of `uartTxLoadStream b` leave the
    chip in `uartTxLoaded b`: `uart_tx` in instruction memory 0, lane enable `0b0001`, `b` alone in
    FIFO 0, and every other register at its reset value (all four lanes at reset, PC 0, the codec,
    both crossbars at identity, streaming off). -/
theorem uartTx_load (b : BitVec 8) : specRun {} (uartTxLoadStream b) = uartTxLoaded b := by
  rw [uartTxLoadStream, frames_step _ _ rfl rfl, uartTxLoadWords, List.foldl_append,
    load_program_state]
  simp only [List.foldl_cons, List.foldl_nil, hostCmdEffect_hostRx0, hostCmdEffect_softReset,
    hostCmdEffect_laneEn]
  rw [allow_lane0 _ (by simp only [ckAllow]; decide)]
  rfl

/-- The load stream never sends command `0x9`, so the serializer is still at its reset value
    (disabled) at the end of it. -/
theorem uartTx_load_eth (b : BitVec 8) : (specRunEth {} (uartTxLoadStream b)).eth = 0#83 := by
  refine eth_frames _ _ rfl rfl rfl ?_
  intro w hw
  simp only [uartTxLoadWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with hw | rfl | rfl | rfl
  · simp only [loadProgramWords, List.mem_mapIdx] at hw
    obtain ⟨i, _, rfl⟩ := hw
    simp only [imemCmd]
    have : BitVec.extractLsb' 28 4 (0x1#4 ++ 0#2 ++ (0#2 : BitVec 2) ++ 0#2 ++
        BitVec.ofNat 6 i ++ uartTx[i]) = 0x1#4 := by plumb_bv_bits
    rw [this]; rfl
  · rw [(hostRxCmd_decode 0#2 b).1]; rfl
  · rfl
  · rfl

/-- After the load stream the RTL's serializer register holds its reset value. -/
theorem rtl_uartTx_load_eth (b : BitVec 8) :
    ethOffReg (rtlRun (initDesignState plumbDesign) (uartTxLoadStream b)) := by
  unfold ethOffReg
  rw [(chip_refines _).eth, uartTx_load_eth]
  rfl

theorem uartTxImem_read (pc : BitVec 6) : readIMem uartTxImem pc = romOf uartTx pc := by
  have := pc.isLt
  simp [readIMem, uartTxImem, Array.getD]
  intro h; omega

-- ============================================================================
-- Boot in run mode
-- ============================================================================

theorem chipRun_succ' (ins : Nat → BitVec 8 × BitVec 8) (st : ChipState) (n : Nat) :
    chipRun ins st (n + 1) = stepChip (chipRun ins st n) true (ins n).1 (ins n).2 := by
  induction n generalizing ins st with
  | zero => rfl
  | succ n ih => rw [chipRun_succ, ih, ← chipRun_succ]

set_option maxRecDepth 20000 in
/-- During its 6 boot cycles `uart_tx` never issues `HOST_RX`, so lane 0 never pops its FIFO. -/
theorem uartTx_boot_nopop (inp : Nat → LaneIn) (t : Nat) (ht : t < 6) :
    ((runF (romOf uartTx) inp {} t).delay == 0#8 &&
      (BitVec.extractLsb' 12 4 (romOf uartTx (runF (romOf uartTx) inp {} t).pc) == Op.HOST_IO) &&
      (BitVec.extractLsb' 8 2 (romOf uartTx (runF (romOf uartTx) inp {} t).pc) == 1#2)) = false := by
  iterate 6 (
    rcases t with _ | t
    · simp [runF_zero, romOf, uartTx_words, Op.HOST_IO]
    lane_step [uartTx_words])
  omega

/-- **Boot on the chip.** From a configured chip with lane 0 at reset (`uart_tx` in instruction
    memory 0, lane 0 enabled, identity output crossbar, streaming off), 6 run-mode cycles bring
    lane 0 to its loop head (`chipUartTxReady`) without touching FIFO 0. -/
theorem chip_uartTx_boot (run : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (run k).1)
    (st : ChipState) (hrom : imem0Holds st (romOf uartTx)) (hen : lane0On st)
    (hsel : st.outSel64 = identitySel64) (hl : st.lane0 = {}) (hse : st.streamEn = false) :
    chipUartTxReady (chipRun run st 6) ∧ (chipRun run st 6).fifo0 = st.fifo0 ∧
      (chipRun run st 6).streamEn = false := by
  have hsim := chip_lane0_eq_runF (romOf uartTx) run hrun st hen hrom
  have hc := chipRun_cfg run hrun st
  have hfifo : ∀ k, k ≤ 6 → (chipRun run st k).fifo0 = st.fifo0 ∧ (chipRun run st k).streamEn = false := by
    intro k hk
    induction k with
    | zero => exact ⟨rfl, hse⟩
    | succ k ih =>
      obtain ⟨hf, hs⟩ := ih (by omega)
      obtain ⟨hs', d, hf'⟩ := stepChip_fifo0_run (chipRun run st k) (run k).1 (run k).2 (hrun k) hs
      rw [chipRun_succ']
      refine ⟨?_, hs'⟩
      rw [hf', (hc k).1, (hc k).2.1, hrom, hsim k, hl]
      unfold lane0On at hen
      rw [hen]
      simp only [beq_self_eq_true, Bool.true_and]
      rw [uartTx_boot_nopop _ k (by omega), stepRxFifo_idle, hf]
  refine ⟨⟨?_, ?_, (hc 6).2.2.2.trans hsel, ?_⟩, (hfifo 6 (Nat.le_refl 6)).1, (hfifo 6 (Nat.le_refl 6)).2⟩
  · intro pc; rw [(hc 6).1]; exact hrom pc
  · unfold lane0On; rw [(hc 6).2.1]; exact hen
  · rw [hsim 6, hl]; exact (uartTx_boot _).2

set_option maxRecDepth 20000 in
/-- The `uart_tx` line during boot: low on cycle 0 (lane reset value), high from cycle 1 on
    (`SETPIN 1, 1` executes on cycle 0). -/
theorem uartTx_boot_pin (inp : Nat → LaneIn) (t : Nat) (ht : t ≤ 6) :
    pinOut (runF (romOf uartTx) inp {} t) 0 = if t = 0 then 0#1 else 1#1 := by
  iterate 7 (
    rcases t with _ | t
    · simp [runF_zero, pinOut]
    lane_step [uartTx_words])
  omega

-- ============================================================================
-- Input streams with a prefix
-- ============================================================================

/-- The input stream `l ++ run`: the cycles of `l`, then `run 0, run 1, ...`. -/
def withPrefix {α : Type} : List α → (Nat → α) → Nat → α
  | [], run, k => run k
  | x :: _, _, 0 => x
  | _ :: l, run, k + 1 => withPrefix l run k

theorem withPrefix_after {α : Type} (l : List α) (run : Nat → α) (t : Nat) :
    withPrefix l run (l.length + t) = run t := by
  induction l with
  | nil => simp [withPrefix]
  | cons x l ih => rw [List.length_cons, show l.length + 1 + t = (l.length + t) + 1 by omega]; exact ih

theorem chipRun_prefix (l : List (BitVec 8 × BitVec 8)) (run : Nat → BitVec 8 × BitVec 8)
    (s : ChipState) (n : Nat) :
    chipRun (withPrefix l run) s (l.length + n) = chipRun run (specRun s l) n := by
  induction l generalizing s with
  | nil => simp [withPrefix, specRun]
  | cons x l ih =>
    obtain ⟨u, v⟩ := x
    rw [List.length_cons, show l.length + 1 + n = (l.length + n) + 1 by omega]
    exact ih _

theorem rtlRunN_prefix (l : List (BitVec 8 × BitVec 8)) (run : Nat → BitVec 8 × BitVec 8)
    (m : ModState) (n : Nat) :
    rtlRunN (withPrefix l run) m (l.length + n) = rtlRunN run (rtlRun m l) n := by
  induction l generalizing m with
  | nil => simp [withPrefix, rtlRun]
  | cons x l ih =>
    obtain ⟨u, v⟩ := x
    have h0 : withPrefix ((u, v) :: l) run 0 = (u, v) := rfl
    have hs : (fun k => withPrefix ((u, v) :: l) run (k + 1)) = withPrefix l run := rfl
    rw [List.length_cons, show l.length + 1 + n = (l.length + n) + 1 by omega, rtlRunN.eq_2, h0, hs,
      rtlRun.eq_2]
    exact ih _

theorem rtlOut_prefix (l : List (BitVec 8 × BitVec 8)) (run : Nat → BitVec 8 × BitVec 8)
    (m : ModState) (t : Nat) :
    rtlOut (withPrefix l run) m (l.length + t) = rtlOut run (rtlRun m l) t := by
  unfold rtlOut
  rw [rtlRunN_prefix, withPrefix_after]

theorem rtlRunN_add (ins : Nat → BitVec 8 × BitVec 8) (m : ModState) (a b : Nat) :
    rtlRunN ins m (a + b) = rtlRunN (fun k => ins (k + a)) (rtlRunN ins m a) b := by
  induction a generalizing ins m with
  | zero => simp; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show rtlRunN (fun k => ins (k + 1)) _ (a + b) = _
    rw [ih]
    simp only [Nat.add_assoc]
    rfl

theorem chipRun_add (ins : Nat → BitVec 8 × BitVec 8) (s : ChipState) (a b : Nat) :
    chipRun ins s (a + b) = chipRun (fun k => ins (k + a)) (chipRun ins s a) b := by
  induction a generalizing ins s with
  | zero => simp; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show chipRun (fun k => ins (k + 1)) _ (a + b) = _
    rw [ih]
    simp only [Nat.add_assoc]
    rfl

theorem rtlOut_add (ins : Nat → BitVec 8 × BitVec 8) (m : ModState) (a t : Nat) :
    rtlOut ins m (a + t) = rtlOut (fun k => ins (k + a)) (rtlRunN ins m a) t := by
  unfold rtlOut
  rw [rtlRunN_add, Nat.add_comm a t]

-- ============================================================================
-- Headline: from power-on reset to the UART frame on the RTL's pin
-- ============================================================================

theorem uartTxLoaded_ready (b : BitVec 8) :
    imem0Holds (uartTxLoaded b) (romOf uartTx) ∧ lane0On (uartTxLoaded b) ∧
    (uartTxLoaded b).outSel64 = identitySel64 ∧ (uartTxLoaded b).lane0 = {} ∧
    (uartTxLoaded b).streamEn = false ∧
    rxFifoHead (uartTxLoaded b).fifo0 = b ∧ rxFifoValid (uartTxLoaded b).fifo0 = 1#1 :=
  ⟨uartTxImem_read, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Offset of the UART frame: 1088 load cycles (17 frames × 64) plus 6 boot cycles. -/
def uartTxFrameStart : Nat := 1094

/-- **From reset to the frame, on the spec chip.** -/
theorem chip_uartTx_from_reset (b : BitVec 8) (run : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (run k).1) :
    ∀ t, t ≤ 85 →
      BitVec.extractLsb' 0 1
        (chipOutputs (chipRun (withPrefix (uartTxLoadStream b) run) {} (uartTxFrameStart + t)) false).uoOut =
        uartTxWave b t := by
  intro t ht
  obtain ⟨hrom, hen, hsel, hl, hse, hh, hv⟩ := uartTxLoaded_ready b
  obtain ⟨hs, hf, -⟩ := chip_uartTx_boot run hrun _ hrom hen hsel hl hse
  rw [show uartTxFrameStart + t = (uartTxLoadStream b).length + (6 + t) by
    rw [uartTxLoadStream_length]; unfold uartTxFrameStart; omega, chipRun_prefix, uartTx_load,
    chipRun_add]
  exact (chip_uartTx_frame b (fun k => run (k + 6)) (fun k => hrun _) _ hs (by rw [hf]; exact hh)
    (by rw [hf]; exact hv)).1 t ht

/-- **UART TX from power-on reset to the RTL's pin.** The `PlumbCore` design starts in its reset
    state `initDesignState plumbDesign`. The host sends `uartTxLoadStream b` (1088 cycles in
    configuration mode: `uart_tx` into lane 0's instruction memory, byte `b` into FIFO 0, soft reset,
    lane enable `0b0001`), then holds `ui_in[7] = 0` forever after (`run`, otherwise arbitrary). On
    every cycle `1094 + t` with `t ≤ 85`, bit 0 of the RTL's `uo_out` is `uartTxWave b t`: idle,
    START, the bits of `b` LSB first at 8 cycles per bit, STOP. -/
theorem rtl_uartTx_from_reset (b : BitVec 8) (run : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (run k).1) :
    ∀ t, t ≤ 85 →
      BitVec.extractLsb' 0 1
        ((rtlOut (withPrefix (uartTxLoadStream b) run) (initDesignState plumbDesign)
          (uartTxFrameStart + t)).bvs 8 "uo_out") = uartTxWave b t := by
  intro t ht
  obtain ⟨hrom, hen, hsel, hl, hse, hh, hv⟩ := uartTxLoaded_ready b
  obtain ⟨hs, hf, -⟩ := chip_uartTx_boot run hrun _ hrom hen hsel hl hse
  have hR := (chip_refines (uartTxLoadStream b)).chip
  rw [specRunEth_chip] at hR
  have hoff := rtl_uartTx_load_eth b
  rw [show ({} : ChipStateEth).chip = {} from rfl, uartTx_load] at hR
  rw [show uartTxFrameStart + t = (uartTxLoadStream b).length + (6 + t) by
    rw [uartTxLoadStream_length]; unfold uartTxFrameStart; omega, rtlOut_prefix, rtlOut_add]
  exact rtl_uartTx_frame b (fun k => run (k + 6)) (fun k => hrun _) _ _ (run_rel_N run _ _ hR 6)
    (Or.inl (run_eth_off run hrun _ _ hR hoff 6)) hs (by rw [hf]; exact hh) (by rw [hf]; exact hv) t ht

/-- **The line while `uart_tx` boots, on the RTL's pin.** Same stream as `rtl_uartTx_from_reset`.
    On the first run-mode cycle (cycle 1088) `uo_out[0]` is 0, lane 0's reset output value, since
    `uo_out` has no output enable; from cycle 1089 to 1094 it is 1 (idle). -/
theorem rtl_uartTx_boot_line (b : BitVec 8) (run : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (run k).1) :
    ∀ t, t ≤ 6 →
      BitVec.extractLsb' 0 1
        ((rtlOut (withPrefix (uartTxLoadStream b) run) (initDesignState plumbDesign)
          (1088 + t)).bvs 8 "uo_out") = if t = 0 then 0#1 else 1#1 := by
  intro t ht
  obtain ⟨hrom, hen, hsel, hl, -, -, -⟩ := uartTxLoaded_ready b
  have hR := (chip_refines (uartTxLoadStream b)).chip
  rw [specRunEth_chip] at hR
  have hoff := rtl_uartTx_load_eth b
  rw [show ({} : ChipStateEth).chip = {} from rfl, uartTx_load] at hR
  rw [show 1088 + t = (uartTxLoadStream b).length + t by rw [uartTxLoadStream_length],
    rtlOut_prefix, rtl_uo_eq run hrun _ _ hR hoff t,
    chip_uo_eq_runF (romOf uartTx) run hrun _ hen hrom hsel t 0 (by omega), hl]
  exact uartTx_boot_pin _ t ht

end Plumb.Proofs.BootToPins
