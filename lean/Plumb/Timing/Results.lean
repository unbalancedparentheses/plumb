import Plumb.Timing.RxSound
import Plumb.Timing.TxSound
import Plumb.Timing.Fixtures
import Plumb.Firmware.Programs
import Plumb.Proofs.ShippedFirmware

/-!
# Timing results by reflection (`Plumb.Timing.Results`)

Every `decide` below runs the checker in the Lean kernel (`decide +kernel`: no `native_decide`, no
`Lean.ofReduceBool`); the conclusions then come from the soundness theorems, which were proved
once for all programs. No theorem here steps the lane model by hand.

- Shipped `uart_rx.pasm` (`uartRx`: loop 7 times, bit 7 sampled by a separate `INBIT` with no
  delay) is proved for transmitter bit periods `P ∈ [23/3, 17/2] ≈ [7.67, 8.5]`, back to back,
  and the range is tight for the checker.
- The old 8-word receiver (`uartRx8`, `firmware/timing/uart_rx_8word_old.pasm`, the program
  shipped before the fix) is the regression example: proved for `P ∈ [8, 8.5]` only, rejected for
  any range reaching below 8 (it is back at its wait head 80 cycles after the START edge, but with
  `P = 7.9` the next START edge can be detected at cycle 79), and `uartRx8_misses_next_start`
  exhibits the lost edge on the lane model; the shipped program catches it on the same input.
- `uart_tx.pasm` is proved to put START at cycle 4 and every later edge exactly 8 cycles apart,
  back at its loop head at cycle 85; this re-derives the waveform of `uartTx_frame` without
  stepping.
-/

namespace Plumb.Timing

open Plumb.Spec Plumb.Spec.Encode Plumb.Firmware

/-! ## UART RX contracts -/

/-- 8N1 receiver on pin 0 with loop head 0, for bit periods `lo ≤ P ≤ hi`. -/
def uart8n1Rx (lo hi : Q) : RxContract :=
  { pin := 0#2, head := 0#6, nData := 8, nStop := 1, pLo := lo, pHi := hi }

theorem analyzeRx_congr {rom : BitVec 6 → BitVec 16} {c c' : RxContract} (h1 : c.pin = c'.pin)
    (h2 : c.head = c'.head) (h3 : c.fuel = c'.fuel) : analyzeRx rom c = analyzeRx rom c' := by
  unfold analyzeRx; rw [h1, h2, h3]

/-! ### Shipped `uart_rx` -/

/-- The schedule of shipped `uart_rx`: samples at `12 + 8k`, `WAITPIN_HI` at 71, head 2 cycles
    after it releases. -/
theorem uartRx_schedule :
    analyzeRx (romOf uartRx) (uart8n1Rx ⟨23, 3⟩ ⟨17, 2⟩) =
      some { samples := [12, 20, 28, 36, 44, 52, 60, 68], waitHi := 71, tail := 2 } := by
  decide +kernel

/-- Shipped `uart_rx` passes for `P ∈ [23/3, 17/2] ≈ [7.67, 8.5]`, back to back. -/
theorem uartRx_ok : checkRx (romOf uartRx) (uart8n1Rx ⟨23, 3⟩ ⟨17, 2⟩) = true := by
  decide +kernel

/-- The range is tight for this checker: bit 7 (sampled at 68) is in its cell only for
    `68/8 ≥ P ≥ 69/9`. -/
theorem uartRx_tight :
    checkRx (romOf uartRx) (uart8n1Rx ⟨76, 10⟩ ⟨17, 2⟩) = false ∧
    checkRx (romOf uartRx) (uart8n1Rx ⟨23, 3⟩ ⟨86, 10⟩) = false := by
  decide +kernel

/-- **Shipped `uart_rx`, back to back, from the checker.** For every transmitter bit period
    `P = a/b ∈ [23/3, 17/2]`, every start phase and every data: from the loop head, the lane
    samples data bit `k` on cycle `12 + 8k` (inside cell `k + 1`) and is back at the head, armed,
    on the first cycle of the next back-to-back frame's START cell. A direct instance of
    `checkRx_sound`. -/
theorem uartRx_b2b_by_checker {a b u v : Nat} (hb : 0 < b) (huv : u < v)
    (hlo : 23 * b ≤ a * 3) (hhi : a * 2 ≤ 17 * b)
    (data : Nat → BitVec 1) (inp : Nat → LaneIn) (s : LaneState) (hs : RxReady 0#2 0#6 s)
    (D : Nat) (hD1 : cellOf a b u v (D - 1) < 10) (hD2 : 10 ≤ cellOf a b u v D)
    (hline : ∀ d, d < D → getBit4 (inp d).inPin 0#2 = frameBit 8 data (cellOf a b u v d)) :
    (∀ k, k < 8 → (runF (romOf uartRx) inp s (12 + 8 * k + 1)).carry = data k) ∧
    RxReady 0#2 0#6 (runF (romOf uartRx) inp s D) := by
  have h := checkRx_sound uartRx_ok hb huv hlo hhi data inp s hs D hD1 hD2 hline
  have hs9 : rxSamples (romOf uartRx) (uart8n1Rx ⟨23, 3⟩ ⟨17, 2⟩) =
      [12, 20, 28, 36, 44, 52, 60, 68] := by
    simp only [rxSamples, uartRx_schedule, Option.map_some, Option.getD_some]
  rw [hs9] at h
  refine ⟨fun k hk => ?_, h.2.2⟩
  have hk' : [12, 20, 28, 36, 44, 52, 60, 68][k]? = some (12 + 8 * k) := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega
  exact (h.2.1 k _ hk').2.2

/-! ### The old 8-word receiver (regression example) -/

theorem uartRx8_schedule :
    analyzeRx (romOf uartRx8) (uart8n1Rx ⟨8, 1⟩ ⟨17, 2⟩) =
      some { samples := [12, 20, 28, 36, 44, 52, 60, 68], waitHi := 78, tail := 2 } := by
  decide +kernel

/-- The old receiver passes for `P ∈ [8, 8.5]` (transmitter on time or slow). -/
theorem uartRx8_ok_8_85 : checkRx (romOf uartRx8) (uart8n1Rx ⟨8, 1⟩ ⟨17, 2⟩) = true := by
  decide +kernel

/-- … and fails the back-to-back contract for `P ∈ [7.9, 8.5]`. -/
theorem uartRx8_fails_79 : checkRx (romOf uartRx8) (uart8n1Rx ⟨79, 10⟩ ⟨17, 2⟩) = false := by
  decide +kernel

/-- **The old receiver fails for every fast transmitter.** For every range whose lower end is
    below 8 cycles per bit, the checker rejects it, on back-to-back readiness
    (`W + L = 80 > 10 · pLo`). -/
theorem uartRx8_fails_any_fast (lo hi : Q) (hfast : lo.num < 8 * lo.den) :
    checkRx (romOf uartRx8) (uart8n1Rx lo hi) = false ∧
    ¬ ((78 + 2) * lo.den ≤ (uart8n1Rx lo hi).frameLen * lo.num) := by
  have hnot : ¬ ((78 + 2) * lo.den ≤ (uart8n1Rx lo hi).frameLen * lo.num) := by
    simp only [uart8n1Rx, RxContract.frameLen]; omega
  refine ⟨?_, hnot⟩
  unfold checkRx
  rw [analyzeRx_congr (c := uart8n1Rx lo hi) (c' := uart8n1Rx ⟨8, 1⟩ ⟨17, 2⟩) rfl rfl rfl,
    uartRx8_schedule]
  simp only [decide_eq_false_iff_not]
  intro h
  exact hnot h.2.2.2.2.2.2.2.2.2.1

/-- The old receiver for `P ∈ [8, 8.5]`, back to back. -/
theorem uartRx8_back_to_back_slow {a b u v : Nat} (hb : 0 < b) (huv : u < v)
    (hlo : 8 * b ≤ a * 1) (hhi : a * 2 ≤ 17 * b)
    (data : Nat → BitVec 1) (inp : Nat → LaneIn) (s : LaneState) (hs : RxReady 0#2 0#6 s)
    (D : Nat) (hD1 : cellOf a b u v (D - 1) < 10) (hD2 : 10 ≤ cellOf a b u v D)
    (hline : ∀ d, d < D → getBit4 (inp d).inPin 0#2 = frameBit 8 data (cellOf a b u v d)) :
    RxReady 0#2 0#6 (runF (romOf uartRx8) inp s D) :=
  (checkRx_sound uartRx8_ok_8_85 hb huv hlo hhi data inp s hs D hD1 hD2 hline).2.2

/-! ## The bug, on the lane model

A transmitter at `P = 7.9` cycles per bit whose START edge falls `0.9` cycles before the
receiver's sampling clock edge. Frame 1 carries `0x55`; frame 2 follows back to back. Cycle 79 is
the first cycle of frame 2's START cell, where the receiver must detect the falling edge; the old
receiver is still executing `JMP rx_idle` there, and when it reaches the head on cycle 80 the
edge is gone (`prevInPin` is already low). The shipped receiver is waiting, armed. -/

/-- The line: cell `j` of frame `j / 10`, frames back to back, both bytes `0x55`. -/
def fastLine (d : Nat) : LaneIn :=
  let j := cellOf 79 10 9 10 d
  { inPin := 0#3 ++ frameBit 8 (fun k => BitVec.extractLsb' k 1 0x55#8) (j % 10) }

/-- The lane at the head, armed. -/
def rxIdleState : LaneState := { prevInPin := 1#4 }

/-- The counterexample satisfies every hypothesis of the receiver contract with `D = 79`. -/
theorem fastLine_is_contract_input :
    cellOf 79 10 9 10 (79 - 1) < 10 ∧ 10 ≤ cellOf 79 10 9 10 79 ∧
    (∀ d, d < 79 → getBit4 (fastLine d).inPin 0#2 =
      frameBit 8 (fun k => BitVec.extractLsb' k 1 0x55#8) (cellOf 79 10 9 10 d)) := by
  decide +kernel

/-- **The old receiver misses the next START at `P = 7.9`.** On cycle 79 (the next frame's
    START) the lane is not at its head; on cycle 80 it is, but the line is already low, so the
    falling edge has passed unseen. -/
theorem uartRx8_misses_next_start :
    ¬ RxReady 0#2 0#6 (runF (romOf uartRx8) (fun d => fastLine d) rxIdleState 79) ∧
    (runF (romOf uartRx8) (fun d => fastLine d) rxIdleState 80).pc = 0#6 ∧
    getBit4 (runF (romOf uartRx8) (fun d => fastLine d) rxIdleState 80).prevInPin 0#2 = 0#1 := by
  unfold RxReady
  decide +kernel

/-- **The shipped receiver catches it.** Same input: on cycle 79 the shipped `uart_rx` is at its
    head, armed (as `uartRx_b2b_by_checker` guarantees for every such input). -/
theorem uartRx_catches_next_start :
    RxReady 0#2 0#6 (runF (romOf uartRx) (fun d => fastLine d) rxIdleState 79) := by
  unfold RxReady
  decide +kernel

/-! ## UART TX -/

/-- 8N1 transmitter on pin 0, loop head 3, 8 cycles per bit. -/
def uart8n1Tx : TxContract := { pin := 0#2, head := 3#6, bitLen := 8, nData := 8, nStop := 1 }

theorem uartTx_schedule : analyzeTx (romOf uartTx) uart8n1Tx = some (4, 85) := by decide +kernel

theorem uartTx_ok : checkTx (romOf uartTx) uart8n1Tx = true := by decide +kernel

theorem txWave_uartTx (byte : BitVec 8) (τ : Nat) :
    txWave uart8n1Tx byte 4 τ = Plumb.Proofs.uartTxWave byte τ := by
  unfold txWave Plumb.Proofs.uartTxWave uart8n1Tx
  simp only
  by_cases h1 : τ < 4
  · simp [h1]
  · by_cases h2 : τ < 12
    · simp [h1, h2, show (τ - 4) / 8 = 0 by omega]
    · by_cases h3 : τ < 76
      · simp [h1, h2, h3, show (τ - 4) / 8 ≠ 0 by omega, show (τ - 4) / 8 ≤ 8 by omega,
          show (τ - 4) / 8 - 1 = (τ - 12) / 8 by omega]
      · simp [h1, h2, h3, show (τ - 4) / 8 ≠ 0 by omega, show ¬ (τ - 4) / 8 ≤ 8 by omega]

/-- **`uart_tx`, from the checker.** The waveform part of `uartTx_frame`, obtained from
    `checkTx_sound` and one kernel evaluation of the checker instead of 85 symbolic steps. -/
theorem uartTx_frame_by_checker (b : BitVec 8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : Plumb.Proofs.uartTxReady s) (hrx : (inp 0).hostRx = b) (hvld : (inp 0).hostRxVld = 1#1) :
    (∀ t, t ≤ 85 →
      pinOut (runF (romOf uartTx) inp s t) 0 = Plumb.Proofs.uartTxWave b t ∧
      oeOut (runF (romOf uartTx) inp s t) 0 = 1#1) ∧
    Plumb.Proofs.uartTxReady (runF (romOf uartTx) inp s 85) := by
  obtain ⟨hpc, hd, hp, ho⟩ := hs
  obtain ⟨t0, T, hsch, -, hwave, hready⟩ :=
    checkTx_sound uartTx_ok b inp s ⟨hpc, hd, hp, ho⟩ hvld hrx
  rw [uartTx_schedule] at hsch
  simp only [Option.some.injEq, Prod.mk.injEq] at hsch
  obtain ⟨rfl, rfl⟩ := hsch
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hwave t ht
    exact ⟨(txWave_uartTx b t) ▸ h1, h2⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hready
    exact ⟨a1, a2, a3, a4⟩

end Plumb.Timing
