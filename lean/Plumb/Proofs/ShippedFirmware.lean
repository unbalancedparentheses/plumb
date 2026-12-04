import Plumb.Firmware.Run
import Plumb.Proofs.BitLemmas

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

Waveform checks close with `bv_bits_all` (`Plumb.Proofs.BitLemmas`), which the kernel checks:
no `bv_bits_all`, so these theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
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
      · simp [runF_zero, pinOut, oeOut, uartTxWave, hp, ho, setBit4] <;> plumb_bv_bits_all
      lane_step [uartTx_words, hrx, hvld])
    omega
  · iterate 85 (lane_step [uartTx_words, hrx, hvld])
    simp [runF_zero, uartTxReady, pinOut, oeOut, hp, ho, setBit4] <;> plumb_bv_bits_all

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
    plumb_bv_bits_all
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

set_option maxHeartbeats 400000 in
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
          plumb_bv_bits_all
      lane_step [spiMaster_words, hrx, hvld])
    omega
  · iterate 47 (lane_step [spiMaster_words, hrx, hvld])
    simp only [runF_zero]
    plumb_bv_bits_all
  · iterate 47 (lane_step [spiMaster_words, hrx, hvld])
    simp [runF_zero]
  · iterate 48 (lane_step [spiMaster_words, hrx, hvld])
    simp [runF_zero, spiReady, pinOut, setBit4] <;> plumb_bv_bits_all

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

/-! The I2C master's SCL rate is a parameter: words 2 and 3 (`lo`, `hi`) are loaded into `r2`
and `r3` at boot and every SCL low and high phase is a `WAITR` on them. The theorems below hold
for every `lo`, `hi`, on the program `i2cMasterAt lo hi`; the shipped `i2c_master.pasm` is
`i2cMasterAt 235 243` (100 kHz at 50 MHz). Waits are crossed with `runF_wait`, and each frame
theorem is assembled from short pieces with `trace_append`. -/

/-- Lane state inside the I2C program: `pc`, pending `delay`, the four registers, both pin
    values 0, and the enables `sda`, `scl` (`1` pulls the line low). -/
def i2cAt (pc : BitVec 6) (dl r0 r1 r2 r3 : BitVec 8) (sda scl : BitVec 1) (s : LaneState) : Prop :=
  s.pc = pc ∧ s.delay = dl ∧ s.r0 = r0 ∧ s.r1 = r1 ∧ s.r2 = r2 ∧ s.r3 = r3 ∧
  pinOut s 0 = 0#1 ∧ pinOut s 1 = 0#1 ∧ oeOut s 0 = sda ∧ oeOut s 1 = scl

/-- The loop head `i2c_wait`: both lines released, both pin values 0, rate registers `lo`, `hi`. -/
def i2cReady (lo hi : BitVec 8) (s : LaneState) : Prop :=
  s.pc = 4#6 ∧ s.delay = 0#8 ∧ s.r2 = lo ∧ s.r3 = hi ∧
  pinOut s 0 = 0#1 ∧ pinOut s 1 = 0#1 ∧ oeOut s 0 = 0#1 ∧ oeOut s 1 = 0#1

/-- What the I2C theorems observe on a cycle: SDA and SCL pin values, then their enables. -/
def i2cObs (s : LaneState) : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 :=
  (pinOut s 0, pinOut s 1, oeOut s 0, oeOut s 1)

theorem i2c_wait_at (rom : BitVec 6 → BitVec 16) (inp : Nat → LaneIn) (s : LaneState)
    {pc : BitVec 6} {dl r0 r1 r2 r3 : BitVec 8} {sda scl : BitVec 1}
    (hs : i2cAt pc dl r0 r1 r2 r3 sda scl s) :
    (∀ t, t ≤ dl.toNat → i2cObs (runF rom inp s t) = (0#1, 0#1, sda, scl)) ∧
    i2cAt pc 0#8 r0 r1 r2 r3 sda scl (runF rom inp s dl.toNat) := by
  obtain ⟨hpc, hd, h0, h1, h2, h3, hp0, hp1, ho0, ho1⟩ := hs
  constructor
  · intro t ht
    obtain ⟨hp, ho⟩ := runF_wait_out rom inp s t (by rw [hd]; exact ht)
    simp only [i2cObs, pinOut, oeOut] at *
    rw [hp, ho]; simp [hp0, hp1, ho0, ho1]
  · obtain ⟨e, p, v, h⟩ := runF_wait_done rom inp s dl.toNat (by rw [hd])
    rw [h]
    exact ⟨hpc, rfl, h0, h1, h2, h3, hp0, hp1, ho0, ho1⟩

/-- The `SHL` the program applies to `r0` once per bit (`OUTBIT` with `msb = 1`). -/
def shl1 (x : BitVec 8) : BitVec 8 := BitVec.extractLsb' 0 7 x ++ 0#1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem i2c_cellA (lo hi x k : BitVec 8) (d : BitVec 1) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 12#6 0#8 x k lo hi d 1#1 s) :
    (∀ j, j ≤ 18 → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) =
      (0#1, 0#1, if j ≤ 16 then d else BitVec.extractLsb' 7 1 x, 1#1)) ∧
    i2cAt 15#6 lo (shl1 x) k lo hi (BitVec.extractLsb' 7 1 x) 1#1
      (runF (romOf (i2cMasterAt lo hi)) inp s 18) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, h0, h1, h2, h3, hp0, hp1, ho0, ho1⟩ := hs
  simp only [pinOut, oeOut] at hpc hd h0 h1 h2 h3 hp0 hp1 ho0 ho1
  subst hpc hd h0 h1 h2 h3
  constructor
  · intro j hj
    iterate 19 (
      rcases j with _ | j
      · simp [runF_zero, i2cObs, pinOut, oeOut, hp0, hp1, ho0, ho1, setBit4] <;> plumb_bv_bits_all
      lane_step [i2cMasterAt_words])
    omega
  · iterate 18 (lane_step [i2cMasterAt_words])
    simp [runF_zero, i2cAt, shl1, pinOut, oeOut, hp0, hp1, ho0, ho1, setBit4] <;> plumb_bv_bits_all


-- `n` instruction cycles of the I2C program from an `i2cAt` state, with every cycle's outputs:
-- the tactic shared by the short pieces below.
set_option hygiene false in
macro "i2c_piece" n:num m:num "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  constructor
  · intro j hj
    iterate $m (
      rcases j with _ | j
      · simp [runF_zero, i2cObs, pinOut, oeOut, *, setBit4] <;> plumb_bv_bits_all
      lane_step [i2cMasterAt_words, $xs,*])
    omega
  · iterate $n (lane_step [i2cMasterAt_words, $xs,*])
    simp [runF_zero, i2cAt, i2cReady, shl1, pinOut, oeOut, *, setBit4] <;> plumb_bv_bits_all))

set_option hygiene false in
macro "i2c_intro" : tactic => `(tactic| (
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, h0, h1, h2, h3, hp0, hp1, ho0, ho1⟩ := hs
  simp only [pinOut, oeOut] at hpc hd h0 h1 h2 h3 hp0 hp1 ho0 ho1
  subst hpc hd h0 h1 h2 h3))


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem i2c_cellB (lo hi x k : BitVec 8) (d : BitVec 1) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 15#6 0#8 x k lo hi d 1#1 s) :
    (∀ j, j ≤ 2 → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) = (0#1, 0#1, d, if j = 0 then 1#1 else 0#1)) ∧
    i2cAt 17#6 hi x k lo hi d 0#1 (runF (romOf (i2cMasterAt lo hi)) inp s 2) := by
  i2c_intro; i2c_piece 2 3 []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem i2c_cellC (lo hi x k : BitVec 8) (d : BitVec 1) (inp : Nat → LaneIn) (s : LaneState)
    (hk : (k - 1#8 != 0#8) = true) (hs : i2cAt 17#6 0#8 x k lo hi d 0#1 s) :
    (∀ j, j ≤ 2 → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) = (0#1, 0#1, d, if j = 0 then 0#1 else 1#1)) ∧
    i2cAt 12#6 0#8 x (k - 1#8) lo hi d 1#1 (runF (romOf (i2cMasterAt lo hi)) inp s 2) := by
  i2c_intro; i2c_piece 2 3 [hk]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem i2c_cellC_last (lo hi x : BitVec 8) (d : BitVec 1) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 17#6 0#8 x 1#8 lo hi d 0#1 s) :
    (∀ j, j ≤ 2 → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) = (0#1, 0#1, d, if j = 0 then 0#1 else 1#1)) ∧
    i2cAt 19#6 0#8 x 0#8 lo hi d 1#1 (runF (romOf (i2cMasterAt lo hi)) inp s 2) := by
  i2c_intro; i2c_piece 2 3 []


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem i2c_startA (lo hi b : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : i2cReady lo hi s)
    (hrx : (inp 0).hostRx = b) (hvld : (inp 0).hostRxVld = 1#1) :
    (∀ j, j ≤ 6 → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) =
      (0#1, 0#1, if j ≤ 4 then 0#1 else 1#1, 0#1)) ∧
    i2cAt 11#6 hi (~~~b) 8#8 lo hi 1#1 0#1 (runF (romOf (i2cMasterAt lo hi)) inp s 6) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, h2, h3, hp0, hp1, ho0, ho1⟩ := hs
  simp only [pinOut, oeOut] at hpc hd h2 h3 hp0 hp1 ho0 ho1
  subst hpc hd h2 h3
  i2c_piece 6 7 [hrx, hvld]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem i2c_startB (lo hi x : BitVec 8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 11#6 0#8 x 8#8 lo hi 1#1 0#1 s) :
    (∀ j, j ≤ 1 → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) =
      (0#1, 0#1, 1#1, if j = 0 then 0#1 else 1#1)) ∧
    i2cAt 12#6 0#8 x 8#8 lo hi 1#1 1#1 (runF (romOf (i2cMasterAt lo hi)) inp s 1) := by
  i2c_intro; i2c_piece 1 2 []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem i2c_ackA (lo hi x : BitVec 8) (d : BitVec 1) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 19#6 0#8 x 0#8 lo hi d 1#1 s) :
    (∀ j, j ≤ 18 → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) =
      (0#1, 0#1, if j ≤ 16 then d else 0#1, 1#1)) ∧
    i2cAt 22#6 lo x 0#8 lo hi 0#1 1#1 (runF (romOf (i2cMasterAt lo hi)) inp s 18) := by
  i2c_intro; i2c_piece 18 19 []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem i2c_ackB (lo hi x : BitVec 8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 22#6 0#8 x 0#8 lo hi 0#1 1#1 s) :
    (∀ j, j ≤ 2 → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) =
      (0#1, 0#1, 0#1, if j = 0 then 1#1 else 0#1)) ∧
    i2cAt 24#6 hi x 0#8 lo hi 0#1 0#1 (runF (romOf (i2cMasterAt lo hi)) inp s 2) := by
  i2c_intro; i2c_piece 2 3 []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem i2c_ackC (lo hi x : BitVec 8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 24#6 0#8 x 0#8 lo hi 0#1 0#1 s) :
    (∀ j, j ≤ 20 → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) =
      (0#1, 0#1, if j ≤ 18 then 0#1 else 1#1, if j ≤ 1 then 0#1 else 1#1)) ∧
    i2cAt 29#6 lo (BitVec.extractLsb' 0 7 x ++ pinIn (inp 0) 0) 0#8 lo hi 1#1 1#1
      (runF (romOf (i2cMasterAt lo hi)) inp s 20) := by
  i2c_intro; i2c_piece 20 21 [pinIn]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem i2c_stopA (lo hi y : BitVec 8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 29#6 0#8 y 0#8 lo hi 1#1 1#1 s) :
    (∀ j, j ≤ 2 → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) =
      (0#1, 0#1, 1#1, if j = 0 then 1#1 else 0#1)) ∧
    i2cAt 31#6 hi y 0#8 lo hi 1#1 0#1 (runF (romOf (i2cMasterAt lo hi)) inp s 2) := by
  i2c_intro; i2c_piece 2 3 []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem i2c_stopB (lo hi y : BitVec 8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 31#6 0#8 y 0#8 lo hi 1#1 0#1 s) :
    (∀ j, j ≤ 2 → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) =
      (0#1, 0#1, if j = 0 then 1#1 else 0#1, 0#1)) ∧
    i2cAt 33#6 lo y 0#8 lo hi 0#1 0#1 (runF (romOf (i2cMasterAt lo hi)) inp s 2) := by
  i2c_intro; i2c_piece 2 3 []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem i2c_stopC (lo hi y : BitVec 8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 33#6 0#8 y 0#8 lo hi 0#1 0#1 s) :
    (∀ j, j ≤ 2 → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) = (0#1, 0#1, 0#1, 0#1)) ∧
    (runF (romOf (i2cMasterAt lo hi)) inp s 1).hostTx = y ∧
    (runF (romOf (i2cMasterAt lo hi)) inp s 1).hostTxVld = 1#1 ∧
    i2cReady lo hi (runF (romOf (i2cMasterAt lo hi)) inp s 2) := by
  i2c_intro
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    iterate 3 (
      rcases j with _ | j
      · simp [runF_zero, i2cObs, pinOut, oeOut, *, setBit4] <;> plumb_bv_bits_all
      lane_step [i2cMasterAt_words])
    omega
  · iterate 1 (lane_step [i2cMasterAt_words])
    simp [runF_zero]
  · iterate 1 (lane_step [i2cMasterAt_words])
    simp [runF_zero]
  · iterate 2 (lane_step [i2cMasterAt_words])
    simp [runF_zero, i2cReady, pinOut, oeOut, *]


/-- SDA and SCL during one data bit cell of the I2C master, `j` cycles after it starts (SCL just
    pulled low): pins 0; SDA's enable keeps the previous value `d` for 16 cycles (data hold) and
    is `bit` from cycle 17; SCL is released (enable 0) on cycles `19 + L .. 20 + L + H`. -/
def i2cCellWave (L H : Nat) (d bit : BitVec 1) (j : Nat) : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 :=
  (0#1, 0#1, if j ≤ 16 then d else bit, if 19 + L ≤ j ∧ j ≤ 20 + L + H then 0#1 else 1#1)

/-- SDA and SCL from the end of the eighth bit to the loop head, `j` cycles in: SDA released for
    the ACK from cycle 17, ACK clock released on `19 + L .. 21 + L + H`, SDA pulled low from
    `39 + L + H`, SCL released for STOP from `41 + 2L + H`, SDA released (STOP) from
    `43 + 2L + 2H`. -/
def i2cTailWave (L H : Nat) (d : BitVec 1) (j : Nat) : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 :=
  (0#1, 0#1,
   if j ≤ 16 then d else if j ≤ 38 + L + H then 0#1 else if j ≤ 42 + 2 * L + 2 * H then 1#1 else 0#1,
   if j ≤ 18 + L then 1#1 else if j ≤ 21 + L + H then 0#1 else if j ≤ 40 + 2 * L + H then 1#1 else 0#1)

macro "wave_tac" : tactic => `(tactic| (
  simp only [i2cCellWave, i2cTailWave, Prod.mk.injEq] <;>
  (repeat' constructor) <;> (repeat' split) <;> first | rfl | omega))

theorem i2c_cell_core (lo hi x k : BitVec 8) (d : BitVec 1) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 12#6 0#8 x k lo hi d 1#1 s) :
    (∀ j, j ≤ 20 + lo.toNat + hi.toNat →
      i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) =
        i2cCellWave lo.toNat hi.toNat d (BitVec.extractLsb' 7 1 x) j) ∧
    i2cAt 17#6 0#8 (shl1 x) k lo hi (BitVec.extractLsb' 7 1 x) 0#1
      (runF (romOf (i2cMasterAt lo hi)) inp s (20 + lo.toNat + hi.toNat)) := by
  obtain ⟨wA, sA⟩ := i2c_cellA lo hi x k d inp s hs
  obtain ⟨wW, sW⟩ := i2c_wait_at _ (fun t => inp (t + 18)) _ sA
  rw [← runF_add] at sW
  obtain ⟨wB, sB⟩ := i2c_cellB lo hi _ k _ (fun t => inp (t + (18 + lo.toNat))) _ sW
  rw [← runF_add] at sB
  obtain ⟨wW2, sW2⟩ := i2c_wait_at _ (fun t => inp (t + (18 + lo.toNat + 2))) _ sB
  rw [← runF_add] at sW2
  have e : 20 + lo.toNat + hi.toNat = 18 + lo.toNat + 2 + hi.toNat := by omega
  refine ⟨?_, by rw [e]; exact sW2⟩
  rw [e]
  refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [wW2 t ht]; wave_tac)
  refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [wB t ht]; wave_tac)
  refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [wW t ht]; wave_tac)
  intro t ht; rw [wA t ht]; wave_tac


/-- **One data bit, not the last.** From the start of a bit cell (`r0 = x`, `k` bits left, SCL
    low, SDA enable `d`), the outputs follow `i2cCellWave` for `22 + L + H` cycles, sending the MSB
    of `x` as SDA's enable, and the next cell starts with `shl1 x` and `k - 1` bits left. -/
theorem i2c_cell (lo hi x k : BitVec 8) (d : BitVec 1) (inp : Nat → LaneIn) (s : LaneState)
    (hk : (k - 1#8 != 0#8) = true) (hs : i2cAt 12#6 0#8 x k lo hi d 1#1 s) :
    (∀ j, j ≤ 22 + lo.toNat + hi.toNat →
      i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) =
        i2cCellWave lo.toNat hi.toNat d (BitVec.extractLsb' 7 1 x) j) ∧
    i2cAt 12#6 0#8 (shl1 x) (k - 1#8) lo hi (BitVec.extractLsb' 7 1 x) 1#1
      (runF (romOf (i2cMasterAt lo hi)) inp s (22 + lo.toNat + hi.toNat)) := by
  obtain ⟨w1, s1⟩ := i2c_cell_core lo hi x k d inp s hs
  obtain ⟨w2, s2⟩ := i2c_cellC lo hi _ k _ (fun t => inp (t + (20 + lo.toNat + hi.toNat))) _ hk s1
  rw [← runF_add] at s2
  have e : 22 + lo.toNat + hi.toNat = 20 + lo.toNat + hi.toNat + 2 := by omega
  refine ⟨?_, by rw [e]; exact s2⟩
  rw [e]
  exact trace_append _ _ _ _ _ _ _ w1 (fun t ht => by rw [w2 t ht]; wave_tac)

/-- **The eighth data bit**: as `i2c_cell`, ending at the ACK code (`pc = 19`). -/
theorem i2c_cell_last (lo hi x : BitVec 8) (d : BitVec 1) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 12#6 0#8 x 1#8 lo hi d 1#1 s) :
    (∀ j, j ≤ 22 + lo.toNat + hi.toNat →
      i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) =
        i2cCellWave lo.toNat hi.toNat d (BitVec.extractLsb' 7 1 x) j) ∧
    i2cAt 19#6 0#8 (shl1 x) 0#8 lo hi (BitVec.extractLsb' 7 1 x) 1#1
      (runF (romOf (i2cMasterAt lo hi)) inp s (22 + lo.toNat + hi.toNat)) := by
  obtain ⟨w1, s1⟩ := i2c_cell_core lo hi x 1#8 d inp s hs
  obtain ⟨w2, s2⟩ := i2c_cellC_last lo hi _ _ (fun t => inp (t + (20 + lo.toNat + hi.toNat))) _ s1
  rw [← runF_add] at s2
  have e : 22 + lo.toNat + hi.toNat = 20 + lo.toNat + hi.toNat + 2 := by omega
  refine ⟨?_, by rw [e]; exact s2⟩
  rw [e]
  exact trace_append _ _ _ _ _ _ _ w1 (fun t ht => by rw [w2 t ht]; wave_tac)

/-- **ACK and STOP.** From the end of the eighth bit (`r0 = 0`), the outputs follow
    `i2cTailWave` for `46 + 3L + 2H` cycles; SDA is sampled on cycle `20 + L + H` (SCL released)
    and published on cycle `45 + 3L + 2H`; then the lane is back at the loop head. -/
theorem i2c_tail (lo hi : BitVec 8) (d : BitVec 1) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cAt 19#6 0#8 0#8 0#8 lo hi d 1#1 s) :
    (∀ j, j ≤ 46 + 3 * lo.toNat + 2 * hi.toNat →
      i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s j) = i2cTailWave lo.toNat hi.toNat d j) ∧
    (runF (romOf (i2cMasterAt lo hi)) inp s (45 + 3 * lo.toNat + 2 * hi.toNat)).hostTx =
      0#7 ++ pinIn (inp (20 + lo.toNat + hi.toNat)) 0 ∧
    (runF (romOf (i2cMasterAt lo hi)) inp s (45 + 3 * lo.toNat + 2 * hi.toNat)).hostTxVld = 1#1 ∧
    i2cReady lo hi (runF (romOf (i2cMasterAt lo hi)) inp s (46 + 3 * lo.toNat + 2 * hi.toNat)) := by
  obtain ⟨w1, s1⟩ := i2c_ackA lo hi _ d inp s hs
  obtain ⟨w2, s2⟩ := i2c_wait_at _ (fun t => inp (t + 18)) _ s1
  rw [← runF_add] at s2
  obtain ⟨w3, s3⟩ := i2c_ackB lo hi _ (fun t => inp (t + (18 + lo.toNat))) _ s2
  rw [← runF_add] at s3
  obtain ⟨w4, s4⟩ := i2c_wait_at _ (fun t => inp (t + (18 + lo.toNat + 2))) _ s3
  rw [← runF_add] at s4
  obtain ⟨w5, s5⟩ := i2c_ackC lo hi _ (fun t => inp (t + (18 + lo.toNat + 2 + hi.toNat))) _ s4
  rw [← runF_add] at s5
  obtain ⟨w6, s6⟩ := i2c_wait_at _ (fun t => inp (t + (18 + lo.toNat + 2 + hi.toNat + 20))) _ s5
  rw [← runF_add] at s6
  obtain ⟨w7, s7⟩ := i2c_stopA lo hi _
    (fun t => inp (t + (18 + lo.toNat + 2 + hi.toNat + 20 + lo.toNat))) _ s6
  rw [← runF_add] at s7
  obtain ⟨w8, s8⟩ := i2c_wait_at _
    (fun t => inp (t + (18 + lo.toNat + 2 + hi.toNat + 20 + lo.toNat + 2))) _ s7
  rw [← runF_add] at s8
  obtain ⟨w9, s9⟩ := i2c_stopB lo hi _
    (fun t => inp (t + (18 + lo.toNat + 2 + hi.toNat + 20 + lo.toNat + 2 + hi.toNat))) _ s8
  rw [← runF_add] at s9
  obtain ⟨w10, s10⟩ := i2c_wait_at _
    (fun t => inp (t + (18 + lo.toNat + 2 + hi.toNat + 20 + lo.toNat + 2 + hi.toNat + 2))) _ s9
  rw [← runF_add] at s10
  obtain ⟨w11, htx, hvl, s11⟩ := i2c_stopC lo hi _
    (fun t => inp (t + (18 + lo.toNat + 2 + hi.toNat + 20 + lo.toNat + 2 + hi.toNat + 2 +
      lo.toNat))) _ s10
  rw [← runF_add] at htx hvl s11
  have e : 46 + 3 * lo.toNat + 2 * hi.toNat =
      18 + lo.toNat + 2 + hi.toNat + 20 + lo.toNat + 2 + hi.toNat + 2 + lo.toNat + 2 := by omega
  have e' : 45 + 3 * lo.toNat + 2 * hi.toNat =
      18 + lo.toNat + 2 + hi.toNat + 20 + lo.toNat + 2 + hi.toNat + 2 + lo.toNat + 1 := by omega
  have hx : BitVec.extractLsb' 0 7 (0#8) = 0#7 := by decide
  refine ⟨?_, ?_, by rw [e']; exact hvl, by rw [e]; exact s11⟩
  · rw [e]
    refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [w11 t ht]; wave_tac)
    refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [w10 t ht]; wave_tac)
    refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [w9 t ht]; wave_tac)
    refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [w8 t ht]; wave_tac)
    refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [w7 t ht]; wave_tac)
    refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [w6 t ht]; wave_tac)
    refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [w5 t ht]; wave_tac)
    refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [w4 t ht]; wave_tac)
    refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [w3 t ht]; wave_tac)
    refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by rw [w2 t ht]; wave_tac)
    intro t ht; rw [w1 t ht]; wave_tac
  · rw [e', htx, hx, show 0 + (18 + lo.toNat + 2 + hi.toNat) = 20 + lo.toNat + hi.toNat by omega]


/-- SDA's enable for data bit `k` (MSB first) of the byte `b`: the inverted bit, so the line
    carries the bit (enable 1 pulls SDA low). -/
def i2cSdaBit (b : BitVec 8) (k : Nat) : BitVec 1 := ~~~(BitVec.extractLsb' (7 - k) 1 b)

/-- SDA's enable when bit cell `k` starts: low from START for the first cell, else the
    previous bit. -/
def i2cSdaPrev (b : BitVec 8) (k : Nat) : BitVec 1 := if k = 0 then 1#1 else i2cSdaBit b (k - 1)

private theorem i2c_next {lo hi x k : BitVec 8} {d : BitVec 1} {inp : Nat → LaneIn} {s : LaneState}
    {n : Nat} (hk : (k - 1#8 != 0#8) = true)
    (h : i2cAt 12#6 0#8 x k lo hi d 1#1 (runF (romOf (i2cMasterAt lo hi)) inp s n)) :
    i2cAt 12#6 0#8 (shl1 x) (k - 1#8) lo hi (BitVec.extractLsb' 7 1 x) 1#1
      (runF (romOf (i2cMasterAt lo hi)) inp s (n + (22 + lo.toNat + hi.toNat))) := by
  rw [runF_add]; exact (i2c_cell lo hi x k d _ _ hk h).2

private theorem i2c_bits {lo hi x k : BitVec 8} {d : BitVec 1} {inp : Nat → LaneIn} {s : LaneState}
    {n : Nat} (hk : (k - 1#8 != 0#8) = true)
    (h : i2cAt 12#6 0#8 x k lo hi d 1#1 (runF (romOf (i2cMasterAt lo hi)) inp s n)) :
    ∀ j, j ≤ 22 + lo.toNat + hi.toNat →
      i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s (n + j)) =
        i2cCellWave lo.toNat hi.toNat d (BitVec.extractLsb' 7 1 x) j := by
  intro j hj; rw [runF_add]; exact (i2c_cell lo hi x k d _ _ hk h).1 j hj

/-- **I2C master, one byte write of the shipped program, at any SCL rate.** At the loop head
    with rate registers `lo`, `hi` (`L`, `H` cycles) and byte `b` in the host FIFO, on every
    cycle up to the loop head again:
    - START: SDA pulled low on cycle 5 while SCL is released; SCL pulled low on `7 + H`;
    - data bit `k` (MSB first) in the cell of `P = 22 + L + H` cycles starting at `7 + H + P k`,
      following `i2cCellWave`: SDA changes only 17 cycles after SCL falls and SCL is released
      on cycles `19 + L .. 20 + L + H` of the cell;
    - ACK clock and STOP in the `46 + 3L + 2H` cycles after the eighth cell, following
      `i2cTailWave`;
    - pin values 0 throughout (open drain: the lane only ever pulls a line low).
    SDA is sampled while SCL is released, `20 + L + H` cycles after the last cell, and published
    (`0` = ACK) one cycle before the lane is back at the loop head. Inputs are arbitrary except
    the host FIFO on cycle 0. -/
theorem i2cMaster_frame (lo hi b : BitVec 8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cReady lo hi s) (hrx : (inp 0).hostRx = b) (hvld : (inp 0).hostRxVld = 1#1) :
    (∀ t, t ≤ 7 + hi.toNat → i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s t) =
      (0#1, 0#1, if t ≤ 4 then 0#1 else 1#1, if t ≤ 6 + hi.toNat then 0#1 else 1#1)) ∧
    (∀ k, k < 8 → ∀ j, j ≤ 22 + lo.toNat + hi.toNat →
      i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s
          (7 + hi.toNat + (22 + lo.toNat + hi.toNat) * k + j)) =
        i2cCellWave lo.toNat hi.toNat (i2cSdaPrev b k) (i2cSdaBit b k) j) ∧
    (∀ j, j ≤ 46 + 3 * lo.toNat + 2 * hi.toNat →
      i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s
          (7 + hi.toNat + (22 + lo.toNat + hi.toNat) * 8 + j)) =
        i2cTailWave lo.toNat hi.toNat (i2cSdaBit b 7) j) ∧
    (runF (romOf (i2cMasterAt lo hi)) inp s
        (7 + hi.toNat + (22 + lo.toNat + hi.toNat) * 8 + 45 + 3 * lo.toNat + 2 * hi.toNat)).hostTx =
      0#7 ++ pinIn (inp (7 + hi.toNat + (22 + lo.toNat + hi.toNat) * 8 + 20 + lo.toNat + hi.toNat)) 0 ∧
    (runF (romOf (i2cMasterAt lo hi)) inp s
        (7 + hi.toNat + (22 + lo.toNat + hi.toNat) * 8 + 45 + 3 * lo.toNat + 2 * hi.toNat)).hostTxVld =
      1#1 ∧
    i2cReady lo hi (runF (romOf (i2cMasterAt lo hi)) inp s
        (7 + hi.toNat + (22 + lo.toNat + hi.toNat) * 8 + 46 + 3 * lo.toNat + 2 * hi.toNat)) := by
  -- START
  obtain ⟨wA, sA⟩ := i2c_startA lo hi b inp s hs hrx hvld
  obtain ⟨wW, sW⟩ := i2c_wait_at _ (fun t => inp (t + 6)) _ sA
  rw [← runF_add] at sW
  obtain ⟨wB, c0⟩ := i2c_startB lo hi _ (fun t => inp (t + (6 + hi.toNat))) _ sW
  rw [← runF_add, show 6 + hi.toNat + 1 = 7 + hi.toNat by omega] at c0
  -- the eight bit cells
  have c1 := i2c_next (by decide) c0
  have c2 := i2c_next (by decide) c1
  have c3 := i2c_next (by decide) c2
  have c4 := i2c_next (by decide) c3
  have c5 := i2c_next (by decide) c4
  have c6 := i2c_next (by decide) c5
  have c7 := i2c_next (by decide) c6
  simp only [BitVec.reduceSub] at c1 c2 c3 c4 c5 c6 c7
  have hlast := i2c_cell_last lo hi _ _ (fun t => inp (t + (7 + hi.toNat + (22 + lo.toNat + hi.toNat) +
    (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) +
    (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat)))) _ c7
  have c8 := hlast.2
  rw [← runF_add] at c8
  have hz : shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (~~~b)))))))) = 0#8 := by
    simp only [shl1]; plumb_bv_bits_all
  rw [hz] at c8
  have hT := i2c_tail lo hi _ (fun t => inp (t + (7 + hi.toNat + (22 + lo.toNat + hi.toNat) +
    (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) +
    (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) +
    (22 + lo.toNat + hi.toNat)))) _ c8
  obtain ⟨wT, htx, hvl, hready⟩ := hT
  rw [← runF_add] at htx hvl hready
  have e8 : 7 + hi.toNat + (22 + lo.toNat + hi.toNat) * 8 =
      7 + hi.toNat + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) +
      (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) +
      (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) := by
    omega
  have hb7 : BitVec.extractLsb' 7 1
      (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (~~~b)))))))) = i2cSdaBit b 7 := by
    simp only [shl1, i2cSdaBit]; plumb_bv_bits_all
  rw [hb7] at wT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 7 + hi.toNat = 6 + hi.toNat + 1 by omega]
    refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by
      rw [wB t ht]; simp only [Prod.mk.injEq]; (repeat' constructor) <;> (repeat' split) <;>
        first | rfl | omega)
    refine trace_append _ _ _ _ _ _ _ ?_ (fun t ht => by
      rw [wW t ht]; simp only [Prod.mk.injEq]; (repeat' constructor) <;> (repeat' split) <;>
        first | rfl | omega)
    intro t ht; rw [wA t ht]; simp only [Prod.mk.injEq]
    (repeat' constructor) <;> (repeat' split) <;> first | rfl | omega
  · intro k hk j hj
    rcases k with _|_|_|_|_|_|_|_|k
    · have hw := i2c_bits (by decide) c0 j hj
      have hb : BitVec.extractLsb' 7 1 (~~~b) = i2cSdaBit b 0 := by simp only [i2cSdaBit]; plumb_bv_bits_all
      rw [hb] at hw
      simpa [i2cSdaPrev] using hw
    · have hw := i2c_bits (by decide) c1 j hj
      have hb : BitVec.extractLsb' 7 1 (shl1 (~~~b)) = i2cSdaBit b 1 := by
        simp only [shl1, i2cSdaBit]; plumb_bv_bits_all
      have hd : BitVec.extractLsb' 7 1 (~~~b) = i2cSdaPrev b 1 := by
        simp only [i2cSdaPrev, i2cSdaBit]; plumb_bv_bits_all
      rw [hb, hd] at hw
      rw [show 7 + hi.toNat + (22 + lo.toNat + hi.toNat) * (0 + 1) + j =
        7 + hi.toNat + (22 + lo.toNat + hi.toNat) + j by omega]
      exact hw
    · have hw := i2c_bits (by decide) c2 j hj
      have hb : BitVec.extractLsb' 7 1 (shl1 (shl1 (~~~b))) = i2cSdaBit b 2 := by
        simp only [shl1, i2cSdaBit]; plumb_bv_bits_all
      have hd : BitVec.extractLsb' 7 1 (shl1 (~~~b)) = i2cSdaPrev b 2 := by
        simp only [shl1, i2cSdaPrev, i2cSdaBit]; plumb_bv_bits_all
      rw [hb, hd] at hw
      rw [show 7 + hi.toNat + (22 + lo.toNat + hi.toNat) * (0 + 1 + 1) + j = 7 + hi.toNat + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + j by omega]
      exact hw
    · have hw := i2c_bits (by decide) c3 j hj
      have hb : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (~~~b)))) = i2cSdaBit b 3 := by
        simp only [shl1, i2cSdaBit]; plumb_bv_bits_all
      have hd : BitVec.extractLsb' 7 1 (shl1 (shl1 (~~~b))) = i2cSdaPrev b 3 := by
        simp only [shl1, i2cSdaPrev, i2cSdaBit]; plumb_bv_bits_all
      rw [hb, hd] at hw
      rw [show 7 + hi.toNat + (22 + lo.toNat + hi.toNat) * (0 + 1 + 1 + 1) + j = 7 + hi.toNat + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + j by omega]
      exact hw
    · have hw := i2c_bits (by decide) c4 j hj
      have hb : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (~~~b))))) = i2cSdaBit b 4 := by
        simp only [shl1, i2cSdaBit]; plumb_bv_bits_all
      have hd : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (~~~b)))) = i2cSdaPrev b 4 := by
        simp only [shl1, i2cSdaPrev, i2cSdaBit]; plumb_bv_bits_all
      rw [hb, hd] at hw
      rw [show 7 + hi.toNat + (22 + lo.toNat + hi.toNat) * (0 + 1 + 1 + 1 + 1) + j = 7 + hi.toNat + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + j by omega]
      exact hw
    · have hw := i2c_bits (by decide) c5 j hj
      have hb : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 (~~~b)))))) = i2cSdaBit b 5 := by
        simp only [shl1, i2cSdaBit]; plumb_bv_bits_all
      have hd : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (~~~b))))) = i2cSdaPrev b 5 := by
        simp only [shl1, i2cSdaPrev, i2cSdaBit]; plumb_bv_bits_all
      rw [hb, hd] at hw
      rw [show 7 + hi.toNat + (22 + lo.toNat + hi.toNat) * (0 + 1 + 1 + 1 + 1 + 1) + j = 7 + hi.toNat + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + j by omega]
      exact hw
    · have hw := i2c_bits (by decide) c6 j hj
      have hb : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (~~~b))))))) = i2cSdaBit b 6 := by
        simp only [shl1, i2cSdaBit]; plumb_bv_bits_all
      have hd : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 (~~~b)))))) = i2cSdaPrev b 6 := by
        simp only [shl1, i2cSdaPrev, i2cSdaBit]; plumb_bv_bits_all
      rw [hb, hd] at hw
      rw [show 7 + hi.toNat + (22 + lo.toNat + hi.toNat) * (0 + 1 + 1 + 1 + 1 + 1 + 1) + j = 7 + hi.toNat + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + j by omega]
      exact hw
    · have hw : i2cObs (runF (romOf (i2cMasterAt lo hi)) inp s (7 + hi.toNat + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + j)) =
          i2cCellWave lo.toNat hi.toNat (BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (~~~b))))))))
            (BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (~~~b))))))))) j := by
        rw [runF_add]; exact hlast.1 j hj
      have hb : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (~~~b)))))))) = i2cSdaBit b 7 := by
        simp only [shl1, i2cSdaBit]; plumb_bv_bits_all
      have hd : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (~~~b))))))) = i2cSdaPrev b 7 := by
        simp only [shl1, i2cSdaPrev, i2cSdaBit]; plumb_bv_bits_all
      rw [hb, hd] at hw
      rw [show 7 + hi.toNat + (22 + lo.toNat + hi.toNat) * (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + j = 7 + hi.toNat + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + (22 + lo.toNat + hi.toNat) + j by omega]
      exact hw
    · omega
  · intro j hj
    rw [e8, runF_add]; exact wT j hj
  · rw [show 7 + hi.toNat + (22 + lo.toNat + hi.toNat) * 8 + 45 + 3 * lo.toNat + 2 * hi.toNat =
      7 + hi.toNat + (22 + lo.toNat + hi.toNat) * 8 + (45 + 3 * lo.toNat + 2 * hi.toNat) by omega,
      e8, htx]
    congr 3; omega
  · rw [show 7 + hi.toNat + (22 + lo.toNat + hi.toNat) * 8 + 45 + 3 * lo.toNat + 2 * hi.toNat =
      7 + hi.toNat + (22 + lo.toNat + hi.toNat) * 8 + (45 + 3 * lo.toNat + 2 * hi.toNat) by omega,
      e8]; exact hvl
  · rw [show 7 + hi.toNat + (22 + lo.toNat + hi.toNat) * 8 + 46 + 3 * lo.toNat + 2 * hi.toNat =
      7 + hi.toNat + (22 + lo.toNat + hi.toNat) * 8 + (46 + 3 * lo.toNat + 2 * hi.toNat) by omega,
      e8]; exact hready


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **I2C master, idle.** With nothing in the host FIFO the program polls for 3 cycles and
    returns to the loop head with both lines released. -/
theorem i2cMaster_idle (lo hi : BitVec 8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : i2cReady lo hi s) (hvld : (inp 0).hostRxVld = 0#1) :
    (∀ t, t ≤ 3 → (runF (romOf (i2cMasterAt lo hi)) inp s t).outPin = s.outPin ∧
                  (runF (romOf (i2cMasterAt lo hi)) inp s t).outOe = s.outOe) ∧
    i2cReady lo hi (runF (romOf (i2cMasterAt lo hi)) inp s 3) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, h2, h3, hp0, hp1, ho0, ho1⟩ := hs
  simp only [pinOut, oeOut] at hpc hd h2 h3 hp0 hp1 ho0 ho1
  subst hpc hd h2 h3
  constructor
  · intro t ht
    iterate 4 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [i2cMasterAt_words, hvld])
    omega
  · iterate 3 (lane_step [i2cMasterAt_words, hvld])
    simp [runF_zero, i2cReady, pinOut, oeOut, hp0, hp1, ho0, ho1]

private theorem ldi_fields (rd : BitVec 2) (imm : BitVec 8) :
    BitVec.extractLsb' 12 4 (Encode.ldi rd imm) = Op.LDI ∧
    BitVec.extractLsb' 10 2 (Encode.ldi rd imm) = rd ∧
    BitVec.extractLsb' 0 8 (Encode.ldi rd imm) = imm := by
  simp only [Encode.ldi, Encode.mk, Op.LDI]; refine ⟨?_, ?_, ?_⟩ <;> plumb_bv_bits_all

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **I2C master, boot, at any rate.** From reset both lines are released and the pin values are
    0 on every cycle, and after 4 cycles the program is at the loop head with the rate words
    `lo`, `hi` in `r2`, `r3`. -/
theorem i2cMaster_boot (lo hi : BitVec 8) (inp : Nat → LaneIn) :
    (∀ t, t ≤ 4 →
      BitVec.extractLsb' 0 2 (runF (romOf (i2cMasterAt lo hi)) inp {} t).outPin = 0#2 ∧
      BitVec.extractLsb' 0 2 (runF (romOf (i2cMasterAt lo hi)) inp {} t).outOe = 0#2) ∧
    i2cReady lo hi (runF (romOf (i2cMasterAt lo hi)) inp {} 4) := by
  have h2 := ldi_fields 2#2 lo
  have h3 := ldi_fields 3#2 hi
  obtain ⟨a2, b2, c2⟩ := h2
  obtain ⟨a3, b3, c3⟩ := h3
  constructor
  · intro t ht
    iterate 5 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [i2cMasterAt_words, a2, b2, c2, a3, b3, c3])
    omega
  · iterate 4 (lane_step [i2cMasterAt_words, a2, b2, c2, a3, b3, c3])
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

/-- In the latch loop `ws_rst` with `m` iterations left, line low. -/
def wsLoop (m : BitVec 8) (s : LaneState) : Prop :=
  s.pc = 19#6 ∧ s.delay = 0#8 ∧ s.r2 = m ∧ pinOut s 0 = 0#1 ∧ oeOut s 0 = 1#1

/-- Line level `j` cycles into a 62-cycle bit cell sending `bit`: low at the cell boundary,
    high for cycles 1–20, then `bit` for cycles 21–40, then low. So a 0 is high for 20 cycles
    (0.40 us at 50 MHz) and a 1 for 40 (0.80 us), out of 62 (1.24 us). -/
def wsWave (bit : BitVec 1) (j : Nat) : BitVec 1 :=
  if j = 0 then 0#1 else if j ≤ 20 then 1#1 else if j ≤ 40 then bit else 0#1

set_option hygiene false in
macro "ws_steps" n:num m:num "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hr0, hr1, hp, ho⟩ := hs
  simp only [pinOut, oeOut] at hpc hd hr0 hr1 hp ho
  subst hpc hd hr0 hr1
  have hbit : BitVec.extractLsb' 7 1 r0 = 0#1 ∨ BitVec.extractLsb' 7 1 r0 = 1#1 := by plumb_bv_bits_all
  rcases hbit with hb | hb <;>
  refine ⟨?_, ?_⟩
  all_goals first
    | (intro j hj
       iterate $m (
         rcases j with _ | j
         · simp [runF_zero, pinOut, oeOut, wsWave, hp, ho, hb, setBit4, $xs,*] <;> plumb_bv_bits_all
         lane_step [ws2812Tx_words, hb, $xs,*])
       omega)
    | (iterate $n (lane_step [ws2812Tx_words, hb, $xs,*])
       simp [runF_zero, wsCell, wsReady, wsLoop, shl1, pinOut, oeOut, ho, setBit4, *] <;> plumb_bv_bits_all)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- One bit cell that is not the last of its byte: 62 cycles of `wsWave` for the MSB of `x`,
    then the next cell starts with `shl1 x` and `k - 1` bits left. -/
theorem ws_cell (x k : BitVec 8) (hk : (k - 1#8 != 0#8) = true) (inp : Nat → LaneIn)
    (s : LaneState) (hs : wsCell x k s) :
    (∀ j, j ≤ 62 → pinOut (runF (romOf ws2812Tx) inp s j) 0 = wsWave (BitVec.extractLsb' 7 1 x) j ∧
                   oeOut (runF (romOf ws2812Tx) inp s j) 0 = 1#1) ∧
    wsCell (shl1 x) (k - 1#8) (runF (romOf ws2812Tx) inp s 62) := by
  ws_steps 62 63 [hk]


set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- The last bit cell of a byte when the next byte is in the host FIFO on its cycle 42: 62
    cycles of `wsWave`, and the next cell starts with that byte and 8 bits left, without a gap. -/
theorem ws_cell_next (x b : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : wsCell x 1#8 s)
    (hrx : (inp 42).hostRx = b) (hvld : (inp 42).hostRxVld = 1#1) :
    (∀ j, j ≤ 62 → pinOut (runF (romOf ws2812Tx) inp s j) 0 = wsWave (BitVec.extractLsb' 7 1 x) j ∧
                   oeOut (runF (romOf ws2812Tx) inp s j) 0 = 1#1) ∧
    wsCell b 8#8 (runF (romOf ws2812Tx) inp s 62) := by
  ws_steps 62 63 [hrx, hvld]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- The last bit cell of a byte when the host FIFO is empty on its cycle 42: 45 cycles of
    `wsWave`, then the latch loop with 60 iterations. -/
theorem ws_cell_end (x : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : wsCell x 1#8 s)
    (hvld : (inp 42).hostRxVld = 0#1) :
    (∀ j, j ≤ 45 → pinOut (runF (romOf ws2812Tx) inp s j) 0 = wsWave (BitVec.extractLsb' 7 1 x) j ∧
                   oeOut (runF (romOf ws2812Tx) inp s j) 0 = 1#1) ∧
    wsLoop 60#8 (runF (romOf ws2812Tx) inp s 45) := by
  ws_steps 45 46 [hvld]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ws_rst_nop (m : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : wsLoop m s) :
    (∀ j, j ≤ 1 → pinOut (runF (romOf ws2812Tx) inp s j) 0 = 0#1 ∧
                  oeOut (runF (romOf ws2812Tx) inp s j) 0 = 1#1) ∧
    ∃ q : LaneState, runF (romOf ws2812Tx) inp s 1 = q ∧ q.pc = 20#6 ∧ q.delay = 249#8 ∧
      q.r2 = m ∧ pinOut q 0 = 0#1 ∧ oeOut q 0 = 1#1 := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hr2, hp, ho⟩ := hs
  simp only [pinOut, oeOut] at hpc hd hr2 hp ho
  subst hpc hd hr2
  constructor
  · intro j hj
    iterate 2 (
      rcases j with _ | j
      · simp [runF_zero, pinOut, oeOut, hp, ho]
      lane_step [ws2812Tx_words])
    omega
  · refine ⟨_, rfl, ?_⟩
    lane_step [ws2812Tx_words]
    simp [runF_zero, pinOut, oeOut, hp, ho]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- One pass of the latch loop: 251 cycles with the line low. -/
theorem ws_rst_iter (m : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : wsLoop m s) :
    (∀ t, t ≤ 251 → pinOut (runF (romOf ws2812Tx) inp s t) 0 = 0#1 ∧
                    oeOut (runF (romOf ws2812Tx) inp s t) 0 = 1#1) ∧
    ((m - 1#8 != 0#8) = true → wsLoop (m - 1#8) (runF (romOf ws2812Tx) inp s 251)) ∧
    ((m - 1#8 != 0#8) = false →
      (runF (romOf ws2812Tx) inp s 251).pc = 21#6 ∧ (runF (romOf ws2812Tx) inp s 251).delay = 0#8 ∧
      pinOut (runF (romOf ws2812Tx) inp s 251) 0 = 0#1 ∧
      oeOut (runF (romOf ws2812Tx) inp s 251) 0 = 1#1) := by
  obtain ⟨w1, q, hq, hpc, hd, hr2, hp, ho⟩ := ws_rst_nop m inp s hs
  obtain ⟨e, p, v, hw⟩ := runF_wait_done (romOf ws2812Tx) (fun k => inp (k + 1)) q 249 (by rw [hd]; rfl)
  have h250 : runF (romOf ws2812Tx) inp s 250 = { q with delay := 0#8, evtOut := e, prevInPin := p, hostTxVld := v } := by
    rw [show (250 : Nat) = 1 + 249 from rfl, runF_add, hq, hw]
  have h251 : runF (romOf ws2812Tx) inp s 251 =
      stepIn (romOf ws2812Tx) { q with delay := 0#8, evtOut := e, prevInPin := p, hostTxVld := v } (inp 250) := by
    rw [show (251 : Nat) = 250 + 1 from rfl, runF_add, h250]; rfl
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := q
  simp only [pinOut, oeOut] at hpc hd hr2 hp ho
  subst hpc hd hr2
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    by_cases h1 : t ≤ 1
    · exact w1 t h1
    by_cases h2 : t ≤ 250
    · obtain ⟨u, rfl⟩ : ∃ u, t = 1 + u := ⟨t - 1, by omega⟩
      rw [runF_add, hq]
      refine (fun h => ?_) (runF_wait_out (romOf ws2812Tx) (fun k => inp (k + 1))
        { pc := 20#6, r0 := r0, r1 := r1, r2 := r2, r3 := r3, outPin := op, outOe := oe,
          delay := 249#8, evtOut := ev, prevInPin := pi, carry := cy, hostTx := htx,
          hostTxVld := hv } u (by simp; omega))
      obtain ⟨hpo, hoo⟩ := h
      simp only [pinOut, oeOut] at *
      rw [hpo, hoo]; exact ⟨hp, ho⟩
    · rw [show t = 251 by omega, h251]
      simp [stepIn, romOf, stepLane, ws2812Tx_words, pinOut, oeOut, hp, ho, Op.DJNZ, Op.NOP, Op.LDI,
        Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN, Op.JMP, setReg, getReg]
  · intro hm
    rw [h251]
    simp [stepIn, romOf, stepLane, ws2812Tx_words, Op.DJNZ, Op.NOP, Op.LDI, Op.ALU, Op.ADDI,
      Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN, Op.JMP, setReg, getReg, hm, wsLoop,
      pinOut, oeOut, hp, ho]
  · intro hm
    rw [h251]
    simp [stepIn, romOf, stepLane, ws2812Tx_words, Op.DJNZ, Op.NOP, Op.LDI, Op.ALU, Op.ADDI,
      Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN, Op.JMP, setReg, getReg, hm,
      pinOut, oeOut, hp, ho]


set_option maxRecDepth 40000 in
/-- The latch loop with `n` passes left: the line stays low for `251 n + 1` cycles, and the lane
    is back at the loop head. -/
theorem ws_rst_loop (n : Nat) (h1 : 1 ≤ n) (h2 : n < 256) (inp : Nat → LaneIn) (s : LaneState)
    (hs : wsLoop (BitVec.ofNat 8 n) s) :
    (∀ t, t ≤ 251 * n + 1 → pinOut (runF (romOf ws2812Tx) inp s t) 0 = 0#1 ∧
                            oeOut (runF (romOf ws2812Tx) inp s t) 0 = 1#1) ∧
    wsReady (runF (romOf ws2812Tx) inp s (251 * n + 1)) := by
  induction n generalizing inp s with
  | zero => omega
  | succ n ih =>
    obtain ⟨w, hmore, hlast⟩ := ws_rst_iter _ inp s hs
    by_cases hn : n = 0
    · subst hn
      have hq := hlast (by decide)
      obtain ⟨hpc, hd, hp, ho⟩ := hq
      have h252 : runF (romOf ws2812Tx) inp s 252 =
          stepIn (romOf ws2812Tx) (runF (romOf ws2812Tx) inp s 251) (inp 251) := by
        rw [show (252 : Nat) = 251 + 1 from rfl, runF_add]; rfl
      generalize runF (romOf ws2812Tx) inp s 251 = q at hpc hd hp ho h252
      obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := q
      simp only [pinOut, oeOut] at hpc hd hp ho
      subst hpc hd
      have hstep : pinOut (runF (romOf ws2812Tx) inp s 252) 0 = 0#1 ∧
          oeOut (runF (romOf ws2812Tx) inp s 252) 0 = 1#1 ∧
          wsReady (runF (romOf ws2812Tx) inp s 252) := by
        rw [h252]
        simp [stepIn, romOf, stepLane, ws2812Tx_words, Op.DJNZ, Op.NOP, Op.LDI, Op.ALU, Op.ADDI,
          Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN, Op.JMP, setReg, getReg, wsReady,
          pinOut, oeOut, hp, ho]
      refine ⟨fun t ht => ?_, hstep.2.2⟩
      by_cases ht' : t ≤ 251
      · exact w t ht'
      · rw [show t = 252 by omega]; exact ⟨hstep.1, hstep.2.1⟩
    · have hne : (BitVec.ofNat 8 (n + 1) - 1#8 != 0#8) = true := by
        have : BitVec.ofNat 8 (n + 1) - 1#8 ≠ 0#8 := by
          intro h
          have := congrArg BitVec.toNat h
          simp [BitVec.toNat_sub] at this
          omega
        simpa using this
      have hq := hmore hne
      have he : BitVec.ofNat 8 (n + 1) - 1#8 = BitVec.ofNat 8 n := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
      rw [he] at hq
      obtain ⟨w2, hr⟩ := ih (by omega) (by omega) (fun k => inp (k + 251)) _ hq
      rw [← runF_add] at hr
      refine ⟨fun t ht => ?_, by rw [show 251 * (n + 1) + 1 = 251 + (251 * n + 1) by omega]; exact hr⟩
      by_cases ht' : t ≤ 251
      · exact w t ht'
      · obtain ⟨u, rfl⟩ : ∃ u, t = 251 + u := ⟨t - 251, by omega⟩
        rw [runF_add]; exact w2 u (by omega)

/-- The last bit cell of a frame, when the host FIFO is empty on its cycle 42: the line follows
    `wsWave` for the cell (low from cycle 41 at the latest) and stays low through cycle 15,106,
    the latch time; the lane is then back at the loop head. -/
theorem ws_cell_latch (x : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : wsCell x 1#8 s)
    (hvld : (inp 42).hostRxVld = 0#1) :
    (∀ t, t ≤ 15106 → pinOut (runF (romOf ws2812Tx) inp s t) 0 = wsWave (BitVec.extractLsb' 7 1 x) t ∧
                      oeOut (runF (romOf ws2812Tx) inp s t) 0 = 1#1) ∧
    wsReady (runF (romOf ws2812Tx) inp s 15106) := by
  obtain ⟨w1, hl⟩ := ws_cell_end x inp s hs hvld
  obtain ⟨w2, hr⟩ := ws_rst_loop 60 (by decide) (by decide) (fun k => inp (k + 45)) _ hl
  rw [← runF_add] at hr
  refine ⟨fun t ht => ?_, hr⟩
  by_cases h : t ≤ 45
  · exact w1 t h
  · obtain ⟨u, rfl⟩ : ∃ u, t = 45 + u := ⟨t - 45, by omega⟩
    rw [runF_add]
    have := w2 u (by omega)
    rw [this.1, this.2]
    have h1 : ¬ (45 + u = 0) := by omega
    have h2 : ¬ (45 + u ≤ 20) := by omega
    have h3 : ¬ (45 + u ≤ 40) := by omega
    simp only [wsWave, h1, h2, h3, if_false, and_self]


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
    wsCell (shl1 x) (k - 1#8) (runF (romOf ws2812Tx) inp s (n + 62)) := by
  rw [runF_add]; exact (ws_cell x k hk _ _ h).2

private theorem ws_bits {x k : BitVec 8} {inp : Nat → LaneIn} {s : LaneState} {n : Nat}
    (hk : (k - 1#8 != 0#8) = true) (h : wsCell x k (runF (romOf ws2812Tx) inp s n)) :
    ∀ j, j ≤ 62 →
      pinOut (runF (romOf ws2812Tx) inp s (n + j)) 0 = wsWave (BitVec.extractLsb' 7 1 x) j ∧
      oeOut (runF (romOf ws2812Tx) inp s (n + j)) 0 = 1#1 := by
  intro j hj; rw [runF_add]; exact (ws_cell x k hk _ _ h).1 j hj

/-- The first seven bit cells of a byte, at an absolute cycle `n`: bit `7 - k` of `x` in the
    cell starting at `n + 62 k`, then the last cell of the byte starts at `n + 434`. -/
theorem ws_byte (x : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (n : Nat)
    (h : wsCell x 8#8 (runF (romOf ws2812Tx) inp s n)) :
    (∀ k, k < 7 → ∀ j, j ≤ 62 →
      pinOut (runF (romOf ws2812Tx) inp s (n + 62 * k + j)) 0 =
        wsWave (BitVec.extractLsb' (7 - k) 1 x) j ∧
      oeOut (runF (romOf ws2812Tx) inp s (n + 62 * k + j)) 0 = 1#1) ∧
    wsCell (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 x))))))) 1#8
      (runF (romOf ws2812Tx) inp s (n + 434)) := by
  have c1 := ws_next (by decide) h
  have c2 := ws_next (by decide) c1
  have c3 := ws_next (by decide) c2
  have c4 := ws_next (by decide) c3
  have c5 := ws_next (by decide) c4
  have c6 := ws_next (by decide) c5
  have c7 := ws_next (by decide) c6
  simp only [BitVec.reduceSub] at c1 c2 c3 c4 c5 c6 c7
  refine ⟨?_, by rw [show n + 434 = n + 62 + 62 + 62 + 62 + 62 + 62 + 62 by omega]; exact c7⟩
  intro k hk j hj
  rcases k with _|_|_|_|_|_|_|k
  · have hw := ws_bits (by decide) h j hj
    simpa using hw
  · have hw := ws_bits (by decide) c1 j hj
    have hb : BitVec.extractLsb' 7 1 (shl1 x) = BitVec.extractLsb' 6 1 x := by
      simp only [shl1]; plumb_bv_bits_all
    rw [hb] at hw; rw [show n + 62 * (0 + 1) + j = n + 62 + j by omega]; exact hw
  · have hw := ws_bits (by decide) c2 j hj
    have hb : BitVec.extractLsb' 7 1 (shl1 (shl1 x)) = BitVec.extractLsb' 5 1 x := by
      simp only [shl1]; plumb_bv_bits_all
    rw [hb] at hw; rw [show n + 62 * (0 + 1 + 1) + j = n + 62 + 62 + j by omega]; exact hw
  · have hw := ws_bits (by decide) c3 j hj
    have hb : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 x))) = BitVec.extractLsb' 4 1 x := by
      simp only [shl1]; plumb_bv_bits_all
    rw [hb] at hw; rw [show n + 62 * (0 + 1 + 1 + 1) + j = n + 62 + 62 + 62 + j by omega]; exact hw
  · have hw := ws_bits (by decide) c4 j hj
    have hb : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 x)))) = BitVec.extractLsb' 3 1 x := by
      simp only [shl1]; plumb_bv_bits_all
    rw [hb] at hw
    rw [show n + 62 * (0 + 1 + 1 + 1 + 1) + j = n + 62 + 62 + 62 + 62 + j by omega]; exact hw
  · have hw := ws_bits (by decide) c5 j hj
    have hb : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 x))))) =
        BitVec.extractLsb' 2 1 x := by
      simp only [shl1]; plumb_bv_bits_all
    rw [hb] at hw
    rw [show n + 62 * (0 + 1 + 1 + 1 + 1 + 1) + j = n + 62 + 62 + 62 + 62 + 62 + j by omega]
    exact hw
  · have hw := ws_bits (by decide) c6 j hj
    have hb : BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 x)))))) =
        BitVec.extractLsb' 1 1 x := by
      simp only [shl1]; plumb_bv_bits_all
    rw [hb] at hw
    rw [show n + 62 * (0 + 1 + 1 + 1 + 1 + 1 + 1) + j = n + 62 + 62 + 62 + 62 + 62 + 62 + j by omega]
    exact hw
  · omega

private theorem ws_bit0 (x : BitVec 8) :
    BitVec.extractLsb' 7 1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 (shl1 x))))))) =
      BitVec.extractLsb' 0 1 x := by
  simp only [shl1]; plumb_bv_bits_all

/-- The cycle on which the program takes byte `i` of a frame from the host FIFO, counted from
    the loop head: cycle 0 for the first byte, and for later ones cycle 42 of the last bit cell
    of the byte before. -/
def wsByteAt (i : Nat) : Nat := if i = 0 then 0 else 496 * i - 17

set_option maxRecDepth 20000 in
/-- The bytes of a frame from the first bit cell of byte 0 at absolute cycle `n`. -/
theorem ws_bytes (bs : List (BitVec 8)) (hne : 0 < bs.length) (inp : Nat → LaneIn) (s : LaneState)
    (n : Nat) (h : wsCell bs[0] 8#8 (runF (romOf ws2812Tx) inp s n))
    (hin : ∀ i (hi : i < bs.length), 1 ≤ i →
      (inp (n + 496 * i - 20)).hostRx = bs[i] ∧ (inp (n + 496 * i - 20)).hostRxVld = 1#1)
    (hend : (inp (n + 496 * bs.length - 20)).hostRxVld = 0#1) :
    (∀ i (hi : i < bs.length), ∀ k, k < 8 → ∀ j, j ≤ 62 →
      pinOut (runF (romOf ws2812Tx) inp s (n + 496 * i + 62 * k + j)) 0 =
        wsWave (BitVec.extractLsb' (7 - k) 1 bs[i]) j ∧
      oeOut (runF (romOf ws2812Tx) inp s (n + 496 * i + 62 * k + j)) 0 = 1#1) ∧
    (∀ t, n + 496 * bs.length ≤ t → t ≤ n + 496 * bs.length + 15044 →
      pinOut (runF (romOf ws2812Tx) inp s t) 0 = 0#1 ∧ oeOut (runF (romOf ws2812Tx) inp s t) 0 = 1#1) ∧
    wsReady (runF (romOf ws2812Tx) inp s (n + 496 * bs.length + 15044)) := by
  induction bs generalizing n with
  | nil => simp at hne
  | cons b rest ih =>
    simp only [List.getElem_cons_zero] at h
    obtain ⟨wb, c7⟩ := ws_byte b inp s n h
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hend
      obtain ⟨wl, hr⟩ := ws_cell_latch _ (fun k => inp (k + (n + 434))) _ c7
        (by show (inp (42 + (n + 434))).hostRxVld = 0#1
            rw [show 42 + (n + 434) = n + 496 * (0 + 1) - 20 by omega]; exact hend)
      rw [← runF_add] at hr
      refine ⟨?_, ?_, ?_⟩
      · intro i hi k hk j hj
        simp only [List.length_cons, List.length_nil] at hi
        obtain rfl : i = 0 := by omega
        by_cases h7 : k < 7
        · simpa using wb k h7 j hj
        · obtain rfl : k = 7 := by omega
          have := wl j (by omega)
          rw [ws_bit0] at this
          rw [show n + 496 * 0 + 62 * 7 + j = n + 434 + j by omega, runF_add]
          simpa using this
      · intro t ht1 ht2
        simp only [List.length_cons, List.length_nil] at ht1 ht2
        obtain ⟨u, rfl⟩ : ∃ u, t = n + 434 + u := ⟨t - (n + 434), by omega⟩
        rw [runF_add]
        have := wl u (by omega)
        rw [this.2]
        refine ⟨?_, rfl⟩
        rw [this.1]
        have h1 : ¬ (u = 0) := by omega
        have h2 : ¬ (u ≤ 20) := by omega
        have h3 : ¬ (u ≤ 40) := by omega
        simp only [wsWave, h1, h2, h3, if_false]
      · simp only [List.length_cons, List.length_nil]
        rw [show n + 496 * (0 + 1) + 15044 = n + 434 + 15106 by omega]; exact hr
    | cons b' rest' =>
      obtain ⟨hrx1, hvl1⟩ := hin 1 (by simp) (Nat.le_refl 1)
      obtain ⟨wn, cn⟩ := ws_cell_next _ b' (fun k => inp (k + (n + 434))) _ c7
        (by show (inp (42 + (n + 434))).hostRx = b'
            rw [show 42 + (n + 434) = n + 496 * 1 - 20 by omega]; simpa using hrx1)
        (by show (inp (42 + (n + 434))).hostRxVld = 1#1
            rw [show 42 + (n + 434) = n + 496 * 1 - 20 by omega]; exact hvl1)
      rw [← runF_add, show n + 434 + 62 = n + 496 by omega] at cn
      have ih' := ih (by simp) (n + 496) (by simpa using cn)
        (fun i hi h1 => by
          have := hin (i + 1) (by simp at hi ⊢; omega) (by omega)
          rw [show n + 496 * (i + 1) - 20 = n + 496 + 496 * i - 20 by omega] at this
          simpa using this)
        (by
          simp only [List.length_cons] at hend ⊢
          rw [show n + 496 + 496 * (rest'.length + 1) - 20 = n + 496 * (rest'.length + 1 + 1) - 20 by omega]
          exact hend)
      obtain ⟨wi, wt, hr⟩ := ih'
      simp only [List.length_cons] at wi wt hr ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro i hi k hk j hj
        rcases i with _ | i
        · by_cases h7 : k < 7
          · simpa using wb k h7 j hj
          · obtain rfl : k = 7 := by omega
            have := wn j hj
            rw [ws_bit0] at this
            rw [show n + 496 * 0 + 62 * 7 + j = n + 434 + j by omega, runF_add]
            simpa using this
        · have := wi i (by omega) k hk j hj
          rw [show n + 496 * (i + 1) + 62 * k + j = n + 496 + 496 * i + 62 * k + j by omega]
          simpa using this
      · intro t ht1 ht2
        exact wt t (by omega) (by omega)
      · rw [show n + 496 * (rest'.length + 1 + 1) + 15044 = n + 496 + 496 * (rest'.length + 1) + 15044 by omega]
        exact hr


/-- **WS2812B, one frame of the shipped program.** At the loop head, with the frame's bytes
    `bs` (three per LED, G R B) arriving in the host FIFO by the cycles `wsByteAt i` and the
    FIFO empty on `wsByteAt bs.length`: the line is low for 3 cycles, then byte `i` is sent in
    the 496 cycles from `3 + 496 i`, bit `7 - k` (MSB first) in the 62-cycle cell starting at
    `3 + 496 i + 62 k`, following `wsWave` on every cycle (high 20 cycles for a 0, 40 for a 1;
    1.24 us cells at 50 MHz), with no gap between bytes. After the last byte the line stays low
    for 15,044 more cycles (with the low end of the last cell, at least 15,066 cycles = 301 us:
    the WS2812B latch/reset time, over 280 us), driven throughout, and the lane is back at the
    loop head. Inputs are arbitrary except the host FIFO on the cycles it is read. -/
theorem ws2812Tx_frame (bs : List (BitVec 8)) (hne : 0 < bs.length) (inp : Nat → LaneIn)
    (s : LaneState) (hs : wsReady s)
    (hin : ∀ i (hi : i < bs.length),
      (inp (wsByteAt i)).hostRx = bs[i] ∧ (inp (wsByteAt i)).hostRxVld = 1#1)
    (hend : (inp (wsByteAt bs.length)).hostRxVld = 0#1) :
    (∀ t, t ≤ 3 → pinOut (runF (romOf ws2812Tx) inp s t) 0 = 0#1 ∧
                  oeOut (runF (romOf ws2812Tx) inp s t) 0 = 1#1) ∧
    (∀ i (hi : i < bs.length), ∀ k, k < 8 → ∀ j, j ≤ 62 →
      pinOut (runF (romOf ws2812Tx) inp s (3 + 496 * i + 62 * k + j)) 0 =
        wsWave (BitVec.extractLsb' (7 - k) 1 bs[i]) j ∧
      oeOut (runF (romOf ws2812Tx) inp s (3 + 496 * i + 62 * k + j)) 0 = 1#1) ∧
    (∀ t, 3 + 496 * bs.length ≤ t → t ≤ 3 + 496 * bs.length + 15044 →
      pinOut (runF (romOf ws2812Tx) inp s t) 0 = 0#1 ∧ oeOut (runF (romOf ws2812Tx) inp s t) 0 = 1#1) ∧
    wsReady (runF (romOf ws2812Tx) inp s (3 + 496 * bs.length + 15044)) := by
  obtain ⟨hrx0, hvl0⟩ := hin 0 hne
  simp only [wsByteAt, if_pos] at hrx0 hvl0
  obtain ⟨hpre, c0⟩ := ws_prelude bs[0] inp s hs hrx0 hvl0
  have hb := ws_bytes bs hne inp s 3 c0
    (fun i hi h1 => by
      have := hin i hi
      simp only [wsByteAt, show i ≠ 0 by omega, if_false] at this
      rw [show 3 + 496 * i - 20 = 496 * i - 17 by omega]; exact this)
    (by
      have := hend
      simp only [wsByteAt, show bs.length ≠ 0 by omega, if_false] at this
      rw [show 3 + 496 * bs.length - 20 = 496 * bs.length - 17 by omega]; exact this)
  exact ⟨hpre, hb⟩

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
