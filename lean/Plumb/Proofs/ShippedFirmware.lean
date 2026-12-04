import Plumb.Firmware.Run

/-!
# Proofs about the shipped firmware (`Plumb.Proofs.ShippedFirmware`)

Each theorem is about a program in `Plumb.Firmware.Programs`, which `make verify-asm` checks is
word for word what `firmware/programs/*.pasm` assembles to. Programs run on one lane of the ISA
model (`stepLane`) against arbitrary inputs (`runF`); a theorem constrains the inputs only on the
cycles where the program reads them.

For each program there are three theorems, all starting from or returning to the program's
loop head (a `*Ready` predicate):

- `*_boot`: from reset, the lane reaches the loop head, with the outputs on the way;
- `*_idle`: with no byte in the host FIFO (or, for UART RX, the line idle), the lane returns to
  the loop head with the outputs unchanged;
- `*_frame`: one full transaction, with the value of each output named on **every** cycle,
  ending back at the loop head.

Because `*_frame` and `*_idle` start and end at the same predicate, `runF_add` chains them into
any sequence of frames and idle polls; `uartTx_frames` does this for a stream of bytes.

Waveform checks close with `bv_decide`, so these theorems also depend on `Lean.ofReduceBool`.
-/

namespace Plumb.Proofs

open Plumb.Spec Plumb.Firmware

-- ============================================================================
-- UART TX (`uart_tx.pasm`)
-- ============================================================================

/-- Line level during one UART TX frame, `t` cycles after the frame starts at the loop head:
    idle until the START bit is driven at `t = 4`, START for 8 cycles, data bit `k` (LSB first)
    on `[12 + 8k, 20 + 8k)`, then STOP from `t = 76`. -/
def uartTxWave (b : BitVec 8) (t : Nat) : BitVec 1 :=
  if t < 4 then 1#1
  else if t < 12 then 0#1
  else if t < 76 then BitVec.extractLsb' ((t - 12) / 8) 1 b
  else 1#1

/-- The loop head `wait_byte`, line idle high and driven. -/
def uartTxReady (s : LaneState) : Prop :=
  s.pc = 3#6 ∧ s.delay = 0#8 ∧ pinOut s 0 = 1#1 ∧ oeOut s 0 = 1#1

set_option maxRecDepth 20000 in
/-- **UART TX, one frame of the shipped program.** At the loop head with a byte `b` waiting in
    the host FIFO, the pin follows `uartTxWave b` on every cycle for 85 cycles (8 cycles per
    bit), stays driven throughout, and the lane is back at the loop head. Other inputs are
    arbitrary. -/
theorem uartTx_frame (b : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : uartTxReady s)
    (hrx : (inp 0).hostRx = b) (hvld : (inp 0).hostRxVld = 1#1) :
    (∀ t, t ≤ 85 →
      pinOut (runF (romOf uartTx) inp s t) 0 = uartTxWave b t ∧
      oeOut (runF (romOf uartTx) inp s t) 0 = 1#1) ∧
    uartTxReady (runF (romOf uartTx) inp s 85) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hp, ho⟩ := hs
  simp only [pinOut, oeOut] at hpc hd hp ho
  subst hpc hd
  constructor
  · intro t ht
    iterate 86 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, oeOut, uartTxWave, hp, ho, setBit4] <;> bv_decide
      lane_step [uartTx_words, hrx, hvld])
    omega
  · iterate 85 (lane_step [uartTx_words, hrx, hvld])
    simp [runF_zero, uartTxReady, pinOut, oeOut, hp, ho, setBit4] <;> bv_decide

set_option maxRecDepth 20000 in
/-- **UART TX, idle.** With nothing in the host FIFO the program polls for 3 cycles and returns
    to the loop head without touching the line. -/
theorem uartTx_idle (inp : Nat → LaneIn) (s : LaneState) (hs : uartTxReady s)
    (hvld : (inp 0).hostRxVld = 0#1) :
    (∀ t, t ≤ 3 → pinOut (runF (romOf uartTx) inp s t) 0 = 1#1 ∧
                  oeOut (runF (romOf uartTx) inp s t) 0 = 1#1) ∧
    uartTxReady (runF (romOf uartTx) inp s 3) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hp, ho⟩ := hs
  simp only [pinOut, oeOut] at hpc hd hp ho
  subst hpc hd
  constructor
  · intro t ht
    iterate 4 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, oeOut, hp, ho]
      lane_step [uartTx_words, hvld])
    omega
  · iterate 3 (lane_step [uartTx_words, hvld])
    simp [runF_zero, uartTxReady, pinOut, oeOut, hp, ho]

set_option maxRecDepth 20000 in
/-- **UART TX, boot.** From reset the program reaches the loop head after 6 cycles, and the
    line is never driven low on the way: the idle level is set (cycle 1) before the driver is
    enabled (cycle 2). -/
theorem uartTx_boot (inp : Nat → LaneIn) :
    (∀ t, t ≤ 6 → oeOut (runF (romOf uartTx) inp {} t) 0 = 1#1 →
                  pinOut (runF (romOf uartTx) inp {} t) 0 = 1#1) ∧
    uartTxReady (runF (romOf uartTx) inp {} 6) := by
  constructor
  · intro t ht
    iterate 7 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, oeOut]
      lane_step [uartTx_words])
    omega
  · iterate 6 (lane_step [uartTx_words])
    simp [runF_zero, uartTxReady, pinOut, oeOut]

/-- **UART TX, a stream of bytes.** If byte `i` of `bs` is at the head of the host FIFO on cycle
    `85 i`, the line carries frame `i` (`uartTxWave bs[i]`) on cycles `85 i .. 85 i + 85`, for every
    `i`, back to back. This is `uartTx_frame` chained with `runF_add`. -/
theorem uartTx_frames (bs : List (BitVec 8)) (inp : Nat → LaneIn) (s : LaneState)
    (hs : uartTxReady s)
    (hin : ∀ i (h : i < bs.length),
      (inp (85 * i)).hostRx = bs[i] ∧ (inp (85 * i)).hostRxVld = 1#1) :
    ∀ i (h : i < bs.length), ∀ t, t ≤ 85 →
      pinOut (runF (romOf uartTx) inp s (85 * i + t)) 0 = uartTxWave bs[i] t := by
  have ready : ∀ i, i ≤ bs.length → uartTxReady (runF (romOf uartTx) inp s (85 * i)) := by
    intro i
    induction i with
    | zero => intro _; simpa [runF_zero] using hs
    | succ i ih =>
      intro hi
      have hlt : i < bs.length := by omega
      obtain ⟨hrx, hvld⟩ := hin i hlt
      have hf := uartTx_frame bs[i] (fun k => inp (k + 85 * i)) _ (ih (by omega))
        (by simpa using hrx) (by simpa using hvld)
      rw [show 85 * (i + 1) = 85 * i + 85 by omega, runF_add]
      exact hf.2
  intro i hi t ht
  obtain ⟨hrx, hvld⟩ := hin i hi
  have hf := uartTx_frame bs[i] (fun k => inp (k + 85 * i)) _ (ready i (by omega))
    (by simpa using hrx) (by simpa using hvld)
  rw [runF_add]
  exact (hf.1 t ht).1

-- ============================================================================
-- UART RX (`uart_rx.pasm`)
-- ============================================================================

/-- The loop head `rx_idle`, having seen the line high on the previous cycle. -/
def uartRxReady (s : LaneState) : Prop :=
  s.pc = 0#6 ∧ s.delay = 0#8 ∧ BitVec.extractLsb' 0 1 s.prevInPin = 1#1

set_option maxRecDepth 20000 in
/-- **UART RX, idle.** While the line stays high the receiver stays at the loop head and
    publishes nothing. -/
theorem uartRx_idle (inp : Nat → LaneIn) (s : LaneState) (hs : uartRxReady s)
    (hhi : pinIn (inp 0) 0 = 1#1) :
    uartRxReady (runF (romOf uartRx) inp s 1) ∧
    (runF (romOf uartRx) inp s 1).hostTxVld = 0#1 := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hp⟩ := hs
  simp only at hpc hd hp
  subst hpc hd
  simp only [pinIn] at hhi
  lane_step [uartRx_words, hp, hhi]
  simp [runF_zero, uartRxReady, hhi]

/-- The cycle on which `uart_rx` is back at its loop head after a frame whose START edge is on
    cycle 0: `WAITPIN_HI` runs on cycle 71 and passes at once if the line is already high (bit 7
    ended early or was a 1), otherwise one cycle later. -/
def uartRxEnd (inp : Nat → LaneIn) : Nat := if pinIn (inp 71) 0 = 1#1 then 73 else 74

set_option maxRecDepth 20000 in
/-- **UART RX, one frame of the shipped program.** The receiver detects the falling edge of
    START on cycle 0 and samples data bit `k` on cycle `12 + 8k`, the centre of the bit cell
    (START covers cycles `0..7`, bit `k` covers `8 + 8k .. 15 + 8k`). If those samples read
    `b` LSB first and the line is high on cycles 72 and 73 (the start of STOP, which nominally
    covers `72..79`), the lane publishes `b` with `hostTxVld` high on cycle 70 and only then,
    pulses event 1 on cycle 71 and only then, and is back at the loop head on cycle
    `uartRxEnd inp` (73, or 74 if the line is still low on cycle 71), 6 or 7 cycles before the
    nominal end of the frame. The line on every other cycle is unconstrained. -/
theorem uartRx_frame (b : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : uartRxReady s)
    (hstart : pinIn (inp 0) 0 = 0#1)
    (hbits : ∀ k, k < 8 → pinIn (inp (12 + 8 * k)) 0 = BitVec.extractLsb' k 1 b)
    (hstop0 : pinIn (inp 72) 0 = 1#1) (hstop1 : pinIn (inp 73) 0 = 1#1) :
    (runF (romOf uartRx) inp s 70).hostTx = b ∧
    (∀ t, 1 ≤ t → t ≤ uartRxEnd inp →
      (runF (romOf uartRx) inp s t).hostTxVld = (if t = 70 then 1#1 else 0#1) ∧
      (runF (romOf uartRx) inp s t).evtOut = (if t = 71 then 1#4 else 0#4)) ∧
    uartRxReady (runF (romOf uartRx) inp s (uartRxEnd inp)) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hp⟩ := hs
  simp only at hpc hd hp
  subst hpc hd
  have h0 := hbits 0 (by omega); have h1 := hbits 1 (by omega)
  have h2 := hbits 2 (by omega); have h3 := hbits 3 (by omega)
  have h4 := hbits 4 (by omega); have h5 := hbits 5 (by omega)
  have h6 := hbits 6 (by omega); have h7 := hbits 7 (by omega)
  unfold uartRxEnd
  simp only [pinIn, Nat.reduceMul, Nat.reduceAdd] at hstart h0 h1 h2 h3 h4 h5 h6 h7 hstop0 hstop1 ⊢
  refine ⟨?_, ?_⟩
  · iterate 70 (lane_step [uartRx_words, hp, hstart])
    simp only [runF_zero]
    bv_decide
  by_cases h71 : BitVec.extractLsb' 0 1 (inp 71).inPin = 1#1
  · simp only [h71, if_true]
    refine ⟨?_, ?_⟩
    · intro t h1t ht
      iterate 74 (
        rcases t with _ | t
        · first | omega | simp [runF_zero]
        lane_step [uartRx_words, hp, hstart, h71, hstop0])
      omega
    · iterate 73 (lane_step [uartRx_words, hp, hstart, h71, hstop0])
      simp [runF_zero, uartRxReady, hstop0]
  · have h71' : BitVec.extractLsb' 0 1 (inp 71).inPin = 0#1 := by
      revert h71; generalize BitVec.extractLsb' 0 1 (inp 71).inPin = x; revert x; decide
    simp only [h71, if_false]
    refine ⟨?_, ?_⟩
    · intro t h1t ht
      iterate 75 (
        rcases t with _ | t
        · first | omega | simp [runF_zero]
        lane_step [uartRx_words, hp, hstart, h71', hstop0, hstop1])
      omega
    · iterate 74 (lane_step [uartRx_words, hp, hstart, h71', hstop0, hstop1])
      simp [runF_zero, uartRxReady, hstop1]

/-- **UART RX, idle for `m` cycles.** `uartRx_idle` iterated: while the line stays high the
    receiver stays at its loop head. -/
theorem uartRx_idle_n (inp : Nat → LaneIn) (s : LaneState) (hs : uartRxReady s) (m : Nat)
    (hhi : ∀ t, t < m → pinIn (inp t) 0 = 1#1) :
    uartRxReady (runF (romOf uartRx) inp s m) := by
  induction m with
  | zero => simpa [runF_zero] using hs
  | succ m ih =>
    rw [runF_add]
    exact (uartRx_idle _ _ (ih fun t ht => hhi t (by omega)) (by simpa using hhi m (by omega))).1

/-- **UART RX, ready for the next frame from cycle 74.** After a frame whose START edge is on
    cycle 0, read as in `uartRx_frame`, if the line stays high (STOP, then idle) from cycle 72
    up to cycle `n - 1`, the receiver is at its loop head, having seen the line high, on every
    cycle `n ≥ 74`. So the next START edge may arrive on any cycle from 74 on, 6 cycles (3/4
    of a bit) before the nominal end of the frame at 80, and `uartRx_frame` applies again
    from there (`uartRx_back_to_back`). -/
theorem uartRx_ready_by (b : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : uartRxReady s)
    (hstart : pinIn (inp 0) 0 = 0#1)
    (hbits : ∀ k, k < 8 → pinIn (inp (12 + 8 * k)) 0 = BitVec.extractLsb' k 1 b)
    (n : Nat) (hn : 74 ≤ n) (hidle : ∀ t, 72 ≤ t → t < n → pinIn (inp t) 0 = 1#1) :
    uartRxReady (runF (romOf uartRx) inp s n) := by
  have hf := uartRx_frame b inp s hs hstart hbits (hidle 72 (by omega) (by omega))
    (hidle 73 (by omega) (by omega))
  have he : uartRxEnd inp ≤ 74 := by unfold uartRxEnd; split <;> omega
  have he' : 73 ≤ uartRxEnd inp := by unfold uartRxEnd; split <;> omega
  obtain ⟨m, rfl⟩ : ∃ m, n = uartRxEnd inp + m := ⟨n - uartRxEnd inp, by omega⟩
  rw [runF_add]
  exact uartRx_idle_n _ _ hf.2.2 m (fun t ht => hidle _ (by omega) (by omega))

/-- **UART RX, two frames back to back.** A second START edge on any cycle `n ≥ 74` after the
    first (the nominal frame is 80 cycles, so up to 6 cycles early) is caught: both bytes are published, `b₁` on cycle 70 and `b₂` on
    cycle `n + 70`. The line must be high from cycle 72 until the second START edge and on
    cycles `n + 72`, `n + 73`; everywhere else only the sampling cycles are constrained. -/
theorem uartRx_back_to_back (b₁ b₂ : BitVec 8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : uartRxReady s) (n : Nat) (hn : 74 ≤ n)
    (hstart₁ : pinIn (inp 0) 0 = 0#1)
    (hbits₁ : ∀ k, k < 8 → pinIn (inp (12 + 8 * k)) 0 = BitVec.extractLsb' k 1 b₁)
    (hidle : ∀ t, 72 ≤ t → t < n → pinIn (inp t) 0 = 1#1)
    (hstart₂ : pinIn (inp n) 0 = 0#1)
    (hbits₂ : ∀ k, k < 8 → pinIn (inp (n + 12 + 8 * k)) 0 = BitVec.extractLsb' k 1 b₂)
    (hstop₂ : pinIn (inp (n + 72)) 0 = 1#1) (hstop₂' : pinIn (inp (n + 73)) 0 = 1#1) :
    (runF (romOf uartRx) inp s 70).hostTx = b₁ ∧
    (runF (romOf uartRx) inp s 70).hostTxVld = 1#1 ∧
    (runF (romOf uartRx) inp s (n + 70)).hostTx = b₂ ∧
    (runF (romOf uartRx) inp s (n + 70)).hostTxVld = 1#1 := by
  have h₁ := uartRx_frame b₁ inp s hs hstart₁ hbits₁ (hidle 72 (by omega) (by omega))
    (hidle 73 (by omega) (by omega))
  have hr := uartRx_ready_by b₁ inp s hs hstart₁ hbits₁ n hn hidle
  have h₂ := uartRx_frame b₂ (fun k => inp (k + n)) _ hr (by simpa using hstart₂)
    (fun k hk => by
      have h := hbits₂ k hk
      rw [show n + 12 + 8 * k = 12 + 8 * k + n by omega] at h
      exact h)
    (by simpa [Nat.add_comm] using hstop₂) (by simpa [Nat.add_comm] using hstop₂')
  have he : 70 ≤ uartRxEnd inp := by unfold uartRxEnd; split <;> omega
  have he₂ : 70 ≤ uartRxEnd (fun k => inp (k + n)) := by unfold uartRxEnd; split <;> omega
  refine ⟨h₁.1, by simpa using (h₁.2.1 70 (by omega) he).1, ?_, ?_⟩
  · rw [runF_add]; exact h₂.1
  · rw [runF_add]; simpa using (h₂.2.1 70 (by omega) he₂).1

-- ============================================================================
-- SPI master (`spi_master.pasm`)
-- ============================================================================

/-- The loop head `spi_wait` with CS_n (pin 2) high and SCLK (pin 1) low. -/
def spiReady (s : LaneState) : Prop :=
  s.pc = 2#6 ∧ s.delay = 0#8 ∧ pinOut s 2 = 1#1 ∧ pinOut s 1 = 0#1

/-- CS_n during one SPI transfer: asserted (low) on cycles `5 .. 45`. -/
def spiCsWave (t : Nat) : BitVec 1 := if 5 ≤ t ∧ t < 46 then 0#1 else 1#1

/-- SCLK during one SPI transfer: high on cycles `7 + 5k` and `8 + 5k` for `k < 8`. -/
def spiSclkWave (t : Nat) : BitVec 1 :=
  if 7 ≤ t ∧ t < 45 ∧ (t - 7) % 5 < 2 then 1#1 else 0#1

/-- MOSI while CS_n is low: bit `7 - k` of the byte (MSB first) on cycles `6 + 5k .. 10 + 5k`,
    so it is set one cycle before each rising SCLK edge and held until after the falling edge. -/
def spiMosiWave (b : BitVec 8) (t : Nat) : BitVec 1 :=
  BitVec.extractLsb' (7 - (t - 6) / 5) 1 b

set_option maxRecDepth 20000 in
/-- **SPI master (mode 0), one transfer of the shipped program.** At the loop head with byte `b`
    waiting in the host FIFO: for 48 cycles CS_n follows `spiCsWave`, SCLK follows
    `spiSclkWave`, MOSI follows `spiMosiWave b` whenever CS_n is low (from cycle 6), and the
    output enables never change. MISO (input pin 0) is sampled on cycle `7 + 5k`, while SCLK is
    high; if those samples are `m` MSB first, the lane publishes `m` on cycle 47. It is back at
    the loop head on cycle 48. -/
theorem spiMaster_frame (b m : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : spiReady s)
    (hrx : (inp 0).hostRx = b) (hvld : (inp 0).hostRxVld = 1#1)
    (hmiso : ∀ k, k < 8 → pinIn (inp (7 + 5 * k)) 0 = BitVec.extractLsb' (7 - k) 1 m) :
    (∀ t, t ≤ 48 →
      pinOut (runF (romOf spiMaster) inp s t) 2 = spiCsWave t ∧
      pinOut (runF (romOf spiMaster) inp s t) 1 = spiSclkWave t ∧
      (6 ≤ t → t < 46 → pinOut (runF (romOf spiMaster) inp s t) 0 = spiMosiWave b t) ∧
      (runF (romOf spiMaster) inp s t).outOe = s.outOe) ∧
    (runF (romOf spiMaster) inp s 47).hostTx = m ∧
    (runF (romOf spiMaster) inp s 47).hostTxVld = 1#1 ∧
    spiReady (runF (romOf spiMaster) inp s 48) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hcs, hck⟩ := hs
  simp only [pinOut] at hpc hd hcs hck
  subst hpc hd
  have h0 := hmiso 0 (by omega); have h1 := hmiso 1 (by omega)
  have h2 := hmiso 2 (by omega); have h3 := hmiso 3 (by omega)
  have h4 := hmiso 4 (by omega); have h5 := hmiso 5 (by omega)
  have h6 := hmiso 6 (by omega); have h7 := hmiso 7 (by omega)
  simp only [pinIn, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    iterate 49 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, spiCsWave, spiSclkWave, spiMosiWave, hcs, hck, setBit4] <;>
          bv_decide
      lane_step [spiMaster_words, hrx, hvld])
    omega
  · iterate 47 (lane_step [spiMaster_words, hrx, hvld])
    simp only [runF_zero]
    bv_decide
  · iterate 47 (lane_step [spiMaster_words, hrx, hvld])
    simp [runF_zero]
  · iterate 48 (lane_step [spiMaster_words, hrx, hvld])
    simp [runF_zero, spiReady, pinOut, setBit4] <;> bv_decide

set_option maxRecDepth 20000 in
/-- **SPI master, idle.** With nothing in the host FIFO the program polls for 3 cycles and
    returns to the loop head with the outputs unchanged. -/
theorem spiMaster_idle (inp : Nat → LaneIn) (s : LaneState) (hs : spiReady s)
    (hvld : (inp 0).hostRxVld = 0#1) :
    (∀ t, t ≤ 3 → (runF (romOf spiMaster) inp s t).outPin = s.outPin ∧
                  (runF (romOf spiMaster) inp s t).outOe = s.outOe) ∧
    spiReady (runF (romOf spiMaster) inp s 3) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hcs, hck⟩ := hs
  simp only [pinOut] at hpc hd hcs hck
  subst hpc hd
  constructor
  · intro t ht
    iterate 4 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [spiMaster_words, hvld])
    omega
  · iterate 3 (lane_step [spiMaster_words, hvld])
    simp [runF_zero, spiReady, pinOut, hcs, hck]

set_option maxRecDepth 20000 in
/-- **SPI master, boot.** From reset the program reaches the loop head after 2 cycles; CS_n is
    set high (cycle 1) before the outputs are enabled (cycle 2), so a driven CS_n is never low,
    and SCLK stays low. -/
theorem spiMaster_boot (inp : Nat → LaneIn) :
    (∀ t, t ≤ 2 → (oeOut (runF (romOf spiMaster) inp {} t) 2 = 1#1 →
                    pinOut (runF (romOf spiMaster) inp {} t) 2 = 1#1) ∧
                  pinOut (runF (romOf spiMaster) inp {} t) 1 = 0#1) ∧
    spiReady (runF (romOf spiMaster) inp {} 2) := by
  constructor
  · intro t ht
    iterate 3 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, oeOut]
      lane_step [spiMaster_words])
    omega
  · iterate 2 (lane_step [spiMaster_words])
    simp [runF_zero, spiReady, pinOut]

-- ============================================================================
-- I2C master (`i2c_master.pasm`)
-- ============================================================================

/-- The loop head `i2c_wait`: both lines released (enables 0) and both pin values 0, so the
    lane can only ever pull a line low. -/
def i2cReady (s : LaneState) : Prop :=
  s.pc = 2#6 ∧ s.delay = 0#8 ∧
  pinOut s 0 = 0#1 ∧ pinOut s 1 = 0#1 ∧ oeOut s 0 = 0#1 ∧ oeOut s 1 = 0#1

/-- SDA enable during one byte write (`1` pulls SDA low): released until START pulls it low on
    cycle 5; data bit `7 - k` from cycle `13 + 9k` (driven as the inverted bit, so the line
    carries the bit); released for the ACK slot from cycle 85; pulled low on cycle 94 and released
    on cycle 101 for STOP. -/
def i2cSdaOeWave (b : BitVec 8) (t : Nat) : BitVec 1 :=
  if t < 5 then 0#1
  else if t < 13 then 1#1
  else if t < 85 then ~~~(BitVec.extractLsb' (7 - (t - 13) / 9) 1 b)
  else if t < 94 then 0#1
  else if t < 101 then 1#1
  else 0#1

/-- SCL enable during one byte write (`1` pulls SCL low): released until cycle 9; for bit `k`
    released (high) on cycles `15 + 9k .. 19 + 9k`; ACK clock high on `88 .. 92`; released for
    STOP from cycle 97. -/
def i2cSclOeWave (t : Nat) : BitVec 1 :=
  if t < 9 then 0#1
  else if t < 15 then 1#1
  else if t < 83 then (if (t - 15) % 9 < 5 then 0#1 else 1#1)
  else if t < 88 then 1#1
  else if t < 93 then 0#1
  else if t < 97 then 1#1
  else 0#1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **I2C master, one byte write of the shipped program.** At the loop head with byte `b` in
    the host FIFO, for 103 cycles: the pin values stay 0 (open drain: the lane never drives a
    line high), SDA's enable follows `i2cSdaOeWave b` and SCL's follows `i2cSclOeWave`. So
    START is SDA falling while SCL is high, each data bit is set while SCL is low and held while
    it is high, and STOP is SDA rising while SCL is high. SDA is sampled for the ACK on cycle 91,
    while SCL is high, and published (`0` = ACK) on cycle 102. Back at the loop head on 103. -/
theorem i2cMaster_frame (b : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : i2cReady s)
    (hrx : (inp 0).hostRx = b) (hvld : (inp 0).hostRxVld = 1#1) :
    (∀ t, t ≤ 103 →
      pinOut (runF (romOf i2cMaster) inp s t) 0 = 0#1 ∧
      pinOut (runF (romOf i2cMaster) inp s t) 1 = 0#1 ∧
      oeOut (runF (romOf i2cMaster) inp s t) 0 = i2cSdaOeWave b t ∧
      oeOut (runF (romOf i2cMaster) inp s t) 1 = i2cSclOeWave t) ∧
    (runF (romOf i2cMaster) inp s 102).hostTx = 0#7 ++ pinIn (inp 91) 0 ∧
    (runF (romOf i2cMaster) inp s 102).hostTxVld = 1#1 ∧
    i2cReady (runF (romOf i2cMaster) inp s 103) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hp0, hp1, ho0, ho1⟩ := hs
  simp only [pinOut, oeOut] at hpc hd hp0 hp1 ho0 ho1
  subst hpc hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    iterate 104 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, oeOut, i2cSdaOeWave, i2cSclOeWave, hp0, hp1, ho0, ho1,
          setBit4] <;> bv_decide
      lane_step [i2cMaster_words, hrx, hvld])
    omega
  · iterate 102 (lane_step [i2cMaster_words, hrx, hvld])
    simp [runF_zero, pinIn]
  · iterate 102 (lane_step [i2cMaster_words, hrx, hvld])
    simp [runF_zero]
  · iterate 103 (lane_step [i2cMaster_words, hrx, hvld])
    simp [runF_zero, i2cReady, pinOut, oeOut, hp0, hp1, ho0, ho1, setBit4] <;> bv_decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **I2C master, idle.** With nothing in the host FIFO the program polls for 3 cycles and
    returns to the loop head with both lines released. -/
theorem i2cMaster_idle (inp : Nat → LaneIn) (s : LaneState) (hs : i2cReady s)
    (hvld : (inp 0).hostRxVld = 0#1) :
    (∀ t, t ≤ 3 → (runF (romOf i2cMaster) inp s t).outPin = s.outPin ∧
                  (runF (romOf i2cMaster) inp s t).outOe = s.outOe) ∧
    i2cReady (runF (romOf i2cMaster) inp s 3) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hp0, hp1, ho0, ho1⟩ := hs
  simp only [pinOut, oeOut] at hpc hd hp0 hp1 ho0 ho1
  subst hpc hd
  constructor
  · intro t ht
    iterate 4 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [i2cMaster_words, hvld])
    omega
  · iterate 3 (lane_step [i2cMaster_words, hvld])
    simp [runF_zero, i2cReady, pinOut, oeOut, hp0, hp1, ho0, ho1]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **I2C master, boot.** From reset both lines are released and the pin values are 0 on every
    cycle, and the program is at the loop head after 2 cycles. -/
theorem i2cMaster_boot (inp : Nat → LaneIn) :
    (∀ t, t ≤ 2 →
      BitVec.extractLsb' 0 2 (runF (romOf i2cMaster) inp {} t).outPin = 0#2 ∧
      BitVec.extractLsb' 0 2 (runF (romOf i2cMaster) inp {} t).outOe = 0#2) ∧
    i2cReady (runF (romOf i2cMaster) inp {} 2) := by
  constructor
  · intro t ht
    iterate 3 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [i2cMaster_words])
    omega
  · iterate 2 (lane_step [i2cMaster_words])
    simp [runF_zero, i2cReady, pinOut, oeOut]

-- ============================================================================
-- WS2812B (`ws2812_tx.pasm`)
-- ============================================================================

/-- The loop head `ws_wait`, line driven low. -/
def wsReady (s : LaneState) : Prop :=
  s.pc = 2#6 ∧ s.delay = 0#8 ∧ pinOut s 0 = 0#1 ∧ oeOut s 0 = 1#1

/-- Start of a bit cell (`ws_bit`) with `x` in `r0` (next bit = its MSB) and `k` bits left. -/
def wsCell (x k : BitVec 8) (s : LaneState) : Prop :=
  s.pc = 6#6 ∧ s.delay = 0#8 ∧ s.r0 = x ∧ s.r1 = k ∧ pinOut s 0 = 0#1 ∧ oeOut s 0 = 1#1

/-- The `SHL` the program applies to `r0` once per bit. -/
def shl1 (x : BitVec 8) : BitVec 8 := BitVec.extractLsb' 0 7 x ++ 0#1

/-- Line level `j` cycles into a bit cell sending `bit`: low at the cell boundary, high for
    cycles 1–5, then `bit` for cycles 6–11, then low. So a 0 is high for 5 cycles and a 1 for 11,
    out of 16. -/
def wsWave (bit : BitVec 1) (j : Nat) : BitVec 1 :=
  if j = 0 then 0#1 else if j < 6 then 1#1 else if j < 12 then bit else 0#1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- One bit cell that is not the last: 16 cycles of `wsWave` for the MSB of `x`, then the next
    cell starts with `shl1 x` and `k - 1` bits left. -/
theorem ws_cell (x k : BitVec 8) (hk : (k - 1#8 != 0#8) = true) (inp : Nat → LaneIn)
    (s : LaneState) (hs : wsCell x k s) :
    (∀ j, j ≤ 16 → pinOut (runF (romOf ws2812Tx) inp s j) 0 = wsWave (BitVec.extractLsb' 7 1 x) j ∧
                   oeOut (runF (romOf ws2812Tx) inp s j) 0 = 1#1) ∧
    wsCell (shl1 x) (k - 1#8) (runF (romOf ws2812Tx) inp s 16) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hr0, hr1, hp, ho⟩ := hs
  simp only [pinOut, oeOut] at hpc hd hr0 hr1 hp ho
  subst hpc hd hr0 hr1
  have hbit : BitVec.extractLsb' 7 1 r0 = 0#1 ∨ BitVec.extractLsb' 7 1 r0 = 1#1 := by bv_decide
  rcases hbit with hb | hb <;>
  refine ⟨?_, ?_⟩
  all_goals first
    | (intro j hj
       iterate 17 (
         rcases j with _ | j
         · simp [runF_zero, pinOut, oeOut, wsWave, hp, ho, hb, setBit4] <;> bv_decide
         lane_step [ws2812Tx_words, hb, hk])
       omega)
    | (iterate 16 (lane_step [ws2812Tx_words, hb, hk])
       simp [runF_zero, wsCell, shl1, pinOut, oeOut, ho, setBit4] <;> bv_decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The last bit cell: 16 cycles of `wsWave`, a cycle of `JMP` with the line low, and the lane
    is back at the loop head. -/
theorem ws_cell_last (x : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : wsCell x 1#8 s) :
    (∀ j, j ≤ 17 → pinOut (runF (romOf ws2812Tx) inp s j) 0 = wsWave (BitVec.extractLsb' 7 1 x) j ∧
                   oeOut (runF (romOf ws2812Tx) inp s j) 0 = 1#1) ∧
    wsReady (runF (romOf ws2812Tx) inp s 17) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hr0, hr1, hp, ho⟩ := hs
  simp only [pinOut, oeOut] at hpc hd hr0 hr1 hp ho
  subst hpc hd hr0 hr1
  have hbit : BitVec.extractLsb' 7 1 r0 = 0#1 ∨ BitVec.extractLsb' 7 1 r0 = 1#1 := by bv_decide
  rcases hbit with hb | hb <;>
  refine ⟨?_, ?_⟩
  all_goals first
    | (intro j hj
       iterate 18 (
         rcases j with _ | j
         · simp [runF_zero, pinOut, oeOut, wsWave, hp, ho, hb, setBit4] <;> bv_decide
         lane_step [ws2812Tx_words, hb])
       omega)
    | (iterate 17 (lane_step [ws2812Tx_words, hb])
       simp [runF_zero, wsReady, pinOut, oeOut, ho, setBit4] <;> bv_decide)

set_option maxRecDepth 20000 in
private theorem ws_prelude (b : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : wsReady s)
    (hrx : (inp 0).hostRx = b) (hvld : (inp 0).hostRxVld = 1#1) :
    (∀ t, t ≤ 3 → pinOut (runF (romOf ws2812Tx) inp s t) 0 = 0#1 ∧
                  oeOut (runF (romOf ws2812Tx) inp s t) 0 = 1#1) ∧
    wsCell b 8#8 (runF (romOf ws2812Tx) inp s 3) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hp, ho⟩ := hs
  simp only [pinOut, oeOut] at hpc hd hp ho
  subst hpc hd
  constructor
  · intro t ht
    iterate 4 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, oeOut, hp, ho]
      lane_step [ws2812Tx_words, hrx, hvld])
    omega
  · iterate 3 (lane_step [ws2812Tx_words, hrx, hvld])
    simp [runF_zero, wsCell, pinOut, oeOut, hp, ho]

private theorem ws_next {x k : BitVec 8} {inp : Nat → LaneIn} {s : LaneState} {n : Nat}
    (hk : (k - 1#8 != 0#8) = true) (h : wsCell x k (runF (romOf ws2812Tx) inp s n)) :
    wsCell (shl1 x) (k - 1#8) (runF (romOf ws2812Tx) inp s (n + 16)) := by
  rw [runF_add]; exact (ws_cell x k hk _ _ h).2

private theorem ws_bits {x k : BitVec 8} {inp : Nat → LaneIn} {s : LaneState} {n : Nat}
    (hk : (k - 1#8 != 0#8) = true) (h : wsCell x k (runF (romOf ws2812Tx) inp s n)) :
    ∀ j, j ≤ 16 →
      pinOut (runF (romOf ws2812Tx) inp s (n + j)) 0 = wsWave (BitVec.extractLsb' 7 1 x) j ∧
      oeOut (runF (romOf ws2812Tx) inp s (n + j)) 0 = 1#1 := by
  intro j hj; rw [runF_add]; exact (ws_cell x k hk _ _ h).1 j hj

/-- **WS2812B, one byte of the shipped program.** At the loop head with byte `b` in the host
    FIFO: the line stays low for 3 cycles, then bit `7 - k` of `b` (MSB first) is sent in the
    16-cycle cell starting at cycle `3 + 16k`, following `wsWave` on every cycle (high 5 cycles
    for a 0, 11 for a 1); the line stays driven throughout, and on cycle 132 the lane is back at
    the loop head with the line low. -/
theorem ws2812Tx_frame (b : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : wsReady s)
    (hrx : (inp 0).hostRx = b) (hvld : (inp 0).hostRxVld = 1#1) :
    (∀ t, t ≤ 3 → pinOut (runF (romOf ws2812Tx) inp s t) 0 = 0#1 ∧
                  oeOut (runF (romOf ws2812Tx) inp s t) 0 = 1#1) ∧
    (∀ k, k < 8 → ∀ j, j ≤ 16 →
      pinOut (runF (romOf ws2812Tx) inp s (3 + 16 * k + j)) 0 =
        wsWave (BitVec.extractLsb' (7 - k) 1 b) j ∧
      oeOut (runF (romOf ws2812Tx) inp s (3 + 16 * k + j)) 0 = 1#1) ∧
    wsReady (runF (romOf ws2812Tx) inp s 132) := by
  obtain ⟨hpre, c0⟩ := ws_prelude b inp s hs hrx hvld
  have c1 := ws_next (by decide) c0
  have c2 := ws_next (by decide) c1
  have c3 := ws_next (by decide) c2
  have c4 := ws_next (by decide) c3
  have c5 := ws_next (by decide) c4
  have c6 := ws_next (by decide) c5
  have c7 := ws_next (by decide) c6
  simp only [BitVec.reduceSub, Nat.reduceAdd] at c1 c2 c3 c4 c5 c6 c7
  refine ⟨hpre, ?_, ?_⟩
  · intro k hk j hj
    rcases k with _|_|_|_|_|_|_|_|k
    · have hw := ws_bits (by decide) c0 j hj
      rw [show 3 + 16 * 0 + j = 3 + j by omega]
      simpa using hw
    · have hw := ws_bits (by decide) c1 j hj
      have hbit : BitVec.extractLsb' 7 1 (shl1 b) = BitVec.extractLsb' 6 1 b := by
        simp only [shl1]; bv_decide
      rw [hbit] at hw
      rw [show 3 + 16 * 1 + j = 19 + j by omega]
      simpa using hw
    · have hw := ws_bits (by decide) c2 j hj
      have hbit : BitVec.extractLsb' 7 1 (shl1 (shl1 b)) = BitVec.extractLsb' 5 1 b := by
        simp only [shl1]; bv_decide
      rw [hbit] at hw
      rw [show 3 + 16 * 2 + j = 35 + j by omega]
      simpa using hw
    · have hw := ws_bits (by decide) c3 j hj
      have hbit : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 b))) = BitVec.extractLsb' 4 1 b := by
        simp only [shl1]; bv_decide
      rw [hbit] at hw
      rw [show 3 + 16 * 3 + j = 51 + j by omega]
      simpa using hw
    · have hw := ws_bits (by decide) c4 j hj
      have hbit : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 b)))) = BitVec.extractLsb' 3 1 b := by
        simp only [shl1]; bv_decide
      rw [hbit] at hw
      rw [show 3 + 16 * 4 + j = 67 + j by omega]
      simpa using hw
    · have hw := ws_bits (by decide) c5 j hj
      have hbit : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 b))))) = BitVec.extractLsb' 2 1 b := by
        simp only [shl1]; bv_decide
      rw [hbit] at hw
      rw [show 3 + 16 * 5 + j = 83 + j by omega]
      simpa using hw
    · have hw := ws_bits (by decide) c6 j hj
      have hbit : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 b)))))) = BitVec.extractLsb' 1 1 b := by
        simp only [shl1]; bv_decide
      rw [hbit] at hw
      rw [show 3 + 16 * 6 + j = 99 + j by omega]
      simpa using hw
    · have hw : pinOut (runF (romOf ws2812Tx) inp s (115 + j)) 0 =
            wsWave (BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 b)))))))) j ∧
          oeOut (runF (romOf ws2812Tx) inp s (115 + j)) 0 = 1#1 := by
        rw [runF_add]; exact (ws_cell_last _ _ _ c7).1 j (by omega)
      have hbit : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 b))))))) = BitVec.extractLsb' 0 1 b := by
        simp only [shl1]; bv_decide
      rw [hbit] at hw
      rw [show 3 + 16 * 7 + j = 115 + j by omega]
      simpa using hw
    · omega
  · have := (ws_cell_last _ (fun k => inp (k + 115)) _ c7).2
    rw [show (132 : Nat) = 115 + 17 from rfl, runF_add]; exact this

set_option maxRecDepth 20000 in
/-- **WS2812B, idle.** With nothing in the host FIFO the program polls for 3 cycles and returns
    to the loop head with the line low. -/
theorem ws2812Tx_idle (inp : Nat → LaneIn) (s : LaneState) (hs : wsReady s)
    (hvld : (inp 0).hostRxVld = 0#1) :
    (∀ t, t ≤ 3 → (runF (romOf ws2812Tx) inp s t).outPin = s.outPin ∧
                  (runF (romOf ws2812Tx) inp s t).outOe = s.outOe) ∧
    wsReady (runF (romOf ws2812Tx) inp s 3) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hp, ho⟩ := hs
  simp only [pinOut, oeOut] at hpc hd hp ho
  subst hpc hd
  constructor
  · intro t ht
    iterate 4 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [ws2812Tx_words, hvld])
    omega
  · iterate 3 (lane_step [ws2812Tx_words, hvld])
    simp [runF_zero, wsReady, pinOut, oeOut, hp, ho]

set_option maxRecDepth 20000 in
/-- **WS2812B, boot.** From reset the line is low on every cycle and the program reaches the
    loop head after 2 cycles. -/
theorem ws2812Tx_boot (inp : Nat → LaneIn) :
    (∀ t, t ≤ 2 → pinOut (runF (romOf ws2812Tx) inp {} t) 0 = 0#1) ∧
    wsReady (runF (romOf ws2812Tx) inp {} 2) := by
  constructor
  · intro t ht
    iterate 3 (
      rcases t with _ | t
      · simp [runF_zero, pinOut]
      lane_step [ws2812Tx_words])
    omega
  · iterate 2 (lane_step [ws2812Tx_words])
    simp [runF_zero, wsReady, pinOut, oeOut]

end Plumb.Proofs
