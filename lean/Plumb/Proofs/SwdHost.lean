import Plumb.Firmware.Run
import Plumb.Proofs.BitLemmas

/-!
# Proofs about the SWD host firmware (`Plumb.Proofs.SwdHost`)

`swdHost` (`firmware/programs/swd_host.pasm`, checked word for word by `make verify-asm`) is an
ARM Serial Wire Debug host. On one lane of the ISA model (`runF`, arbitrary inputs) with pin 0 =
SWDIO and pin 1 = SWCLK, this file proves, in the style of `Plumb.Proofs.ShippedFirmware`:

- `swd_boot`, `swd_idle`: from reset SWDIO is never driven low and SWCLK never high, and only
  pins 0 and 1 are ever enabled; with nothing in the host FIFO nothing moves.
- `swd_write_byte` (+ `swd_raw_cmd`, `swd_write_next`, `swd_write_done`, `swd_bytes_idle`): a
  host byte is clocked out LSB first in eight 9-cycle cells, SWDIO driven throughout, each bit
  set 2 cycles before the rising SWCLK edge and held 2 cycles past the falling edge.
- The read transaction, segment by segment: `swd_read_cmd`, `swd_turnaround_ack` (SWDIO released
  after the request's last falling edge and before the turnaround clock; the ACK is sampled in
  the low phase of the three cells after it and published as `ACK << 5`), `swd_data_byte`
  (8 bits sampled LSB first and published), `swd_parity`, `swd_tail` (turnaround clock with
  SWDIO still released, then SWDIO driven high again only after SWCLK has fallen).
- `swd_read_frame`: the whole read transaction for any request byte with the tokens on time:
  the outputs on every one of its 456 cycles, the 32 data bits and parity published, back at
  the loop head. `swd_read_fail`: a non-OK ACK is published, one turnaround, SWDIO driven high,
  back at the loop head after 134 cycles. `swd_raw_frame`: a whole raw-write command of `n`
  bytes. With the `*_idle` lemmas, the host may also pause the lane (SWCLK low) at any FIFO
  poll; the segment theorems start and end at the poll predicates so they chain either way.

Proved about the ISA model of one lane, not the chip: the lane-2 pin routing (identity
crossbar, `uio[1:0]`) and the FIFO / cfg-mode readback behaviour are covered by the cocotb test
(`test_19_swd_host_reads_rp2040_dpidr`) and by the chip-level theorems for other programs.

Each SWD bit is a 9-cycle cell: SWCLK low for 4 cycles then high for 5 (5.56 MHz at 50 MHz).
Waveform checks close with `bv_bits_all` (`Plumb.Proofs.BitLemmas`), which the kernel checks:
no `bv_bits_all`, so these theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Plumb.Proofs

open Plumb.Spec Plumb.Firmware

/-- SWDIO's output value (pin 0). -/
abbrev swdio (s : LaneState) : BitVec 1 := pinOut s 0
/-- SWCLK (pin 1). -/
abbrev swclk (s : LaneState) : BitVec 1 := pinOut s 1

/-- The loop head `cmd`: SWCLK low, SWDIO and SWCLK driven, nothing else enabled. -/
def swdReady (s : LaneState) : Prop :=
  s.pc = 2#6 ∧ s.delay = 0#8 ∧ s.outOe = 3#4 ∧ swclk s = 0#1

/-- The byte loop head `bytes` with `k` bytes left in the command and `m` in `r3` (`0` for a read
    transaction, the byte count for a raw write). -/
def swdBytes (k m : BitVec 8) (s : LaneState) : Prop :=
  s.pc = 8#6 ∧ s.delay = 0#8 ∧ s.r2 = k ∧ s.r3 = m ∧ s.outOe = 3#4 ∧ swclk s = 0#1

/-- SWCLK during one 8-bit run of cells (write or read): high on cycles `6 + 9j .. 10 + 9j`. -/
def swdCellClk (t : Nat) : BitVec 1 :=
  if 6 ≤ t ∧ t < 75 ∧ (t - 6) % 9 < 5 then 1#1 else 0#1

set_option maxRecDepth 20000 in
/-- **SWD host, boot.** From reset the lane is at the loop head after 2 cycles. On the way SWCLK
    is never high, SWDIO is never driven low (its value is set to 1 on cycle 1, before the
    drivers are enabled on cycle 2), and pins 2 and 3 are never enabled. -/
theorem swd_boot (inp : Nat → LaneIn) :
    (∀ t, t ≤ 2 →
      swclk (runF (romOf swdHost) inp {} t) = 0#1 ∧
      (oeOut (runF (romOf swdHost) inp {} t) 0 = 1#1 → swdio (runF (romOf swdHost) inp {} t) = 1#1) ∧
      BitVec.extractLsb' 2 2 (runF (romOf swdHost) inp {} t).outOe = 0#2) ∧
    swdReady (runF (romOf swdHost) inp {} 2) ∧ swdio (runF (romOf swdHost) inp {} 2) = 1#1 := by
  constructor
  · intro t ht
    iterate 3 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, oeOut]
      lane_step [swdHost_words])
    omega
  · iterate 2 (lane_step [swdHost_words])
    simp [runF_zero, swdReady, pinOut]

set_option maxRecDepth 20000 in
/-- **SWD host, idle.** With nothing in the host FIFO the lane polls for 3 cycles and is back at
    the loop head with all outputs unchanged. -/
theorem swd_idle (inp : Nat → LaneIn) (s : LaneState) (hs : swdReady s)
    (hvld : (inp 0).hostRxVld = 0#1) :
    (∀ t, t ≤ 3 → (runF (romOf swdHost) inp s t).outPin = s.outPin ∧
                  (runF (romOf swdHost) inp s t).outOe = s.outOe) ∧
    swdReady (runF (romOf swdHost) inp s 3) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, ho, hc⟩ := hs
  simp only [pinOut] at hpc hd ho hc
  subst hpc hd ho
  constructor
  · intro t ht
    iterate 4 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [swdHost_words, hvld])
    omega
  · iterate 3 (lane_step [swdHost_words, hvld])
    simp [runF_zero, swdReady, pinOut, hc]

set_option maxRecDepth 20000 in
/-- **Raw write command.** At the loop head with a nonzero command byte `n` in the FIFO, the
    lane is at the byte loop with `n` bytes to send after 4 cycles, outputs unchanged. -/
theorem swd_raw_cmd (n : BitVec 8) (hn : n ≠ 0#8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : swdReady s) (hrx : (inp 0).hostRx = n) (hvld : (inp 0).hostRxVld = 1#1) :
    (∀ t, t ≤ 4 → (runF (romOf swdHost) inp s t).outPin = s.outPin ∧
                  (runF (romOf swdHost) inp s t).outOe = s.outOe) ∧
    swdBytes n n (runF (romOf swdHost) inp s 4) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, ho, hc⟩ := hs
  simp only [pinOut] at hpc hd ho hc
  subst hpc hd ho
  have hn' : (n != 0#8) = true := by simpa using hn
  constructor
  · intro t ht
    iterate 5 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [swdHost_words, hrx, hvld, hn'])
    omega
  · iterate 4 (lane_step [swdHost_words, hrx, hvld, hn'])
    simp [runF_zero, swdBytes, pinOut, hc]

set_option maxRecDepth 20000 in
/-- **Read command.** At the loop head with command byte `0` in the FIFO, the lane is at the
    byte loop with one byte (the request) to send and `r3 = 0` after 5 cycles, outputs
    unchanged. -/
theorem swd_read_cmd (inp : Nat → LaneIn) (s : LaneState) (hs : swdReady s)
    (hrx : (inp 0).hostRx = 0#8) (hvld : (inp 0).hostRxVld = 1#1) :
    (∀ t, t ≤ 5 → (runF (romOf swdHost) inp s t).outPin = s.outPin ∧
                  (runF (romOf swdHost) inp s t).outOe = s.outOe) ∧
    swdBytes 1#8 0#8 (runF (romOf swdHost) inp s 5) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, ho, hc⟩ := hs
  simp only [pinOut] at hpc hd ho hc
  subst hpc hd ho
  constructor
  · intro t ht
    iterate 6 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [swdHost_words, hrx, hvld])
    omega
  · iterate 5 (lane_step [swdHost_words, hrx, hvld])
    simp [runF_zero, swdBytes, pinOut, hc]

set_option maxRecDepth 20000 in
/-- **Byte loop, waiting.** With nothing in the FIFO the byte loop polls for 3 cycles and comes
    back with outputs unchanged (SWCLK stays low, so the SWD bus is simply paused). -/
theorem swd_bytes_idle (k m : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : swdBytes k m s)
    (hvld : (inp 0).hostRxVld = 0#1) :
    (∀ t, t ≤ 3 → (runF (romOf swdHost) inp s t).outPin = s.outPin ∧
                  (runF (romOf swdHost) inp s t).outOe = s.outOe) ∧
    swdBytes k m (runF (romOf swdHost) inp s 3) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hk, hm, ho, hc⟩ := hs
  simp only [pinOut] at hpc hd hk hm ho hc
  subst hpc hd hk hm ho
  constructor
  · intro t ht
    iterate 4 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [swdHost_words, hvld])
    omega
  · iterate 3 (lane_step [swdHost_words, hvld])
    simp [runF_zero, swdBytes, pinOut, hc]

/-- End of a byte: at `DJNZ r2` (word 17) with `k` bytes left and `m` in `r3`, `r0 = 0`. -/
def swdByteDone (k m : BitVec 8) (s : LaneState) : Prop :=
  s.pc = 17#6 ∧ s.delay = 0#8 ∧ s.r0 = 0#8 ∧ s.r2 = k ∧ s.r3 = m ∧ s.outOe = 3#4 ∧ swclk s = 0#1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- **SWD host, one byte clocked out.** At the byte loop with byte `b` in the FIFO: for 75 cycles
    SWDIO and SWCLK stay driven (and nothing else), SWCLK follows `swdCellClk` (eight 9-cycle
    cells, rising on cycle `6 + 9j`, falling on `11 + 9j`), and SWDIO keeps its value until
    cycle 4, then carries bit `j` of `b` (LSB first) on cycles `4 + 9j .. 12 + 9j`: set 2 cycles
    before the rising edge and held until 2 cycles after the falling edge. Then the lane is at
    `DJNZ r2` with `r0 = 0`. -/
theorem swd_write_byte (b k m : BitVec 8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : swdBytes k m s) (hrx : (inp 0).hostRx = b) (hvld : (inp 0).hostRxVld = 1#1) :
    (∀ t, t ≤ 75 →
      (runF (romOf swdHost) inp s t).outOe = 3#4 ∧
      swclk (runF (romOf swdHost) inp s t) = swdCellClk t ∧
      (t < 4 → swdio (runF (romOf swdHost) inp s t) = swdio s) ∧
      (4 ≤ t → swdio (runF (romOf swdHost) inp s t) = BitVec.extractLsb' ((t - 4) / 9) 1 b)) ∧
    swdByteDone k m (runF (romOf swdHost) inp s 75) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hk, hm, ho, hc⟩ := hs
  simp only [pinOut] at hpc hd hk hm ho hc
  subst hpc hd hk hm ho
  constructor
  · intro t ht
    iterate 76 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, swdCellClk, hc, setBit4] <;> plumb_bv_bits_all
      lane_step [swdHost_words, hrx, hvld])
    omega
  · iterate 75 (lane_step [swdHost_words, hrx, hvld])
    simp [runF_zero, swdByteDone, pinOut, setBit4] <;> plumb_bv_bits_all

set_option maxRecDepth 20000 in
/-- More bytes in the command: `DJNZ r2` goes back to the byte loop (1 cycle, outputs
    unchanged). -/
theorem swd_write_next (k m : BitVec 8) (hk : (k - 1#8 != 0#8) = true) (inp : Nat → LaneIn)
    (s : LaneState) (hs : swdByteDone k m s) :
    (runF (romOf swdHost) inp s 1).outPin = s.outPin ∧
    (runF (romOf swdHost) inp s 1).outOe = s.outOe ∧
    swdBytes (k - 1#8) m (runF (romOf swdHost) inp s 1) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, h0, hk', hm, ho, hc⟩ := hs
  simp only [pinOut] at hpc hd h0 hk' hm ho hc
  subst hpc hd h0 hk' hm ho
  lane_step [swdHost_words, hk]
  simp [runF_zero, swdBytes, pinOut, hc]

set_option maxRecDepth 20000 in
/-- Last byte of a raw write (`r3 = m ≠ 0`): back at the loop head after 2 cycles, outputs
    unchanged. -/
theorem swd_write_done (m : BitVec 8) (hm : m ≠ 0#8) (inp : Nat → LaneIn) (s : LaneState)
    (hs : swdByteDone 1#8 m s) :
    (∀ t, t ≤ 2 → (runF (romOf swdHost) inp s t).outPin = s.outPin ∧
                  (runF (romOf swdHost) inp s t).outOe = s.outOe) ∧
    swdReady (runF (romOf swdHost) inp s 2) := by
  have hm2 : (m != 0#8) = true := by simpa using hm
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, h0, hk', hm', ho, hc⟩ := hs
  simp only [pinOut] at hpc hd h0 hk' hm' ho hc
  subst hpc hd h0 hk' hm' ho
  constructor
  · intro t ht
    iterate 3 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [swdHost_words, hm2])
    omega
  · iterate 2 (lane_step [swdHost_words, hm2])
    simp [runF_zero, swdReady, pinOut, hc]

-- ----------------------------------------------------------------------------
-- Read transaction
-- ----------------------------------------------------------------------------

/-- Output enables after the request: both pins driven for 3 cycles, then SWDIO released. -/
def swdTrnOe (t : Nat) : BitVec 4 := if t < 3 then 3#4 else 2#4

/-- SWCLK from the end of the request to the ACK decision: turnaround cell high on cycles
    `6 .. 10`, then ACK cell `j` high on `15 + 9j .. 19 + 9j`. -/
def swdAckClk (t : Nat) : BitVec 1 :=
  if (6 ≤ t ∧ t < 11) ∨ (15 ≤ t ∧ t < 38 ∧ (t - 15) % 9 < 5) then 1#1 else 0#1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- **Turnaround and ACK.** Right after the request byte of a read (`DJNZ r2` with one byte
    left, `r3 = 0`): SWDIO is released on cycle 3, after the request's last falling edge and
    before the turnaround clock rises on cycle 6, and stays released; SWCLK follows
    `swdAckClk`; SWDIO's value (the park bit, still driven until cycle 3) is not touched. The
    ACK bits are sampled on cycles 12, 21 and 30, in the low phase of the three
    cells after the turnaround (the target drives each after the previous rising edge). The lane
    publishes `ACK << 5` on cycle 40 (the only `hostTxVld` pulse), and on cycle 43 it has
    branched: to `ok` (word 41) if the ACK is `001` (OK), otherwise to `tail` (word 34). -/
theorem swd_turnaround_ack (a0 a1 a2 : BitVec 1) (inp : Nat → LaneIn) (s : LaneState)
    (hs : swdByteDone 1#8 0#8 s)
    (h0 : pinIn (inp 12) 0 = a0) (h1 : pinIn (inp 21) 0 = a1) (h2 : pinIn (inp 30) 0 = a2) :
    (∀ t, t ≤ 43 →
      (runF (romOf swdHost) inp s t).outOe = swdTrnOe t ∧
      swclk (runF (romOf swdHost) inp s t) = swdAckClk t ∧
      swdio (runF (romOf swdHost) inp s t) = swdio s ∧
      (1 ≤ t → (runF (romOf swdHost) inp s t).hostTxVld = if t = 40 then 1#1 else 0#1)) ∧
    (runF (romOf swdHost) inp s 40).hostTx = a2 ++ a1 ++ a0 ++ 0#5 ∧
    (runF (romOf swdHost) inp s 43).pc = (if a2 ++ a1 ++ a0 = 1#3 then 41#6 else 34#6) ∧
    (runF (romOf swdHost) inp s 43).delay = 0#8 ∧
    (runF (romOf swdHost) inp s 43).r0 = a2 ++ a1 ++ a0 ++ 0#5 ∧
    (runF (romOf swdHost) inp s 43).outOe = 2#4 ∧
    swclk (runF (romOf swdHost) inp s 43) = 0#1 := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, h0', hk', hm', ho, hc⟩ := hs
  simp only [pinOut] at hpc hd h0' hk' hm' ho hc
  subst hpc hd h0' hk' hm' ho
  simp only [pinIn] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    iterate 44 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, swdTrnOe, swdAckClk, hc] <;> plumb_bv_bits_all
      lane_step [swdHost_words])
    omega
  · iterate 40 (lane_step [swdHost_words])
    simp only [runF_zero]
    plumb_bv_bits_all
  · iterate 43 (lane_step [swdHost_words])
    simp only [runF_zero, pinOut]
    by_cases hok : a2 ++ a1 ++ a0 = 1#3
    · simp [hok, h0, h1, h2]
      plumb_bv_bits_all
    · simp [hok, h0, h1, h2]
      plumb_bv_bits_all

/-- A state on the `ok` branch (word 41), SWDIO released, SWCLK low. -/
def swdAckOk (s : LaneState) : Prop :=
  s.pc = 41#6 ∧ s.delay = 0#8 ∧ s.outOe = 2#4 ∧ swclk s = 0#1

/-- The data loop head `dbyte` (word 42), waiting for a token, `k` data bytes left, SWDIO
    released, SWCLK low. -/
def swdData (k : BitVec 8) (s : LaneState) : Prop :=
  s.pc = 42#6 ∧ s.delay = 0#8 ∧ s.r2 = k ∧ s.outOe = 2#4 ∧ swclk s = 0#1

/-- `ptok` (word 53), waiting for the token before the parity bit. -/
def swdPar (s : LaneState) : Prop :=
  s.pc = 53#6 ∧ s.delay = 0#8 ∧ s.outOe = 2#4 ∧ swclk s = 0#1

/-- `tail` (word 34) with `v` in `r0`, SWDIO released, SWCLK low. -/
def swdTail (v : BitVec 8) (s : LaneState) : Prop :=
  s.pc = 34#6 ∧ s.delay = 0#8 ∧ s.r0 = v ∧ s.outOe = 2#4 ∧ swclk s = 0#1

set_option maxRecDepth 20000 in
/-- ACK OK: one cycle to set up 4 data bytes, outputs unchanged. -/
theorem swd_ack_ok (inp : Nat → LaneIn) (s : LaneState) (hs : swdAckOk s) :
    (runF (romOf swdHost) inp s 1).outPin = s.outPin ∧
    (runF (romOf swdHost) inp s 1).outOe = s.outOe ∧
    swdData 4#8 (runF (romOf swdHost) inp s 1) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, ho, hc⟩ := hs
  simp only [pinOut] at hpc hd ho hc
  subst hpc hd ho
  lane_step [swdHost_words]
  simp [runF_zero, swdData, pinOut, hc]

set_option maxRecDepth 20000 in
/-- **Waiting for a token** (data loop). With nothing in the FIFO the lane polls for 3 cycles
    and comes back with outputs unchanged: SWCLK stays low and SWDIO stays released, so the
    target keeps driving the bit it has put on the line. -/
theorem swd_data_idle (k : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : swdData k s)
    (hvld : (inp 0).hostRxVld = 0#1) :
    (∀ t, t ≤ 3 → (runF (romOf swdHost) inp s t).outPin = s.outPin ∧
                  (runF (romOf swdHost) inp s t).outOe = s.outOe) ∧
    swdData k (runF (romOf swdHost) inp s 3) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hk, ho, hc⟩ := hs
  simp only [pinOut] at hpc hd hk ho hc
  subst hpc hd hk ho
  constructor
  · intro t ht
    iterate 4 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [swdHost_words, hvld])
    omega
  · iterate 3 (lane_step [swdHost_words, hvld])
    simp [runF_zero, swdData, pinOut, hc]

set_option maxRecDepth 20000 in
/-- **Waiting for a token** (before parity): as `swd_data_idle`. -/
theorem swd_par_idle (inp : Nat → LaneIn) (s : LaneState) (hs : swdPar s)
    (hvld : (inp 0).hostRxVld = 0#1) :
    (∀ t, t ≤ 3 → (runF (romOf swdHost) inp s t).outPin = s.outPin ∧
                  (runF (romOf swdHost) inp s t).outOe = s.outOe) ∧
    swdPar (runF (romOf swdHost) inp s 3) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, ho, hc⟩ := hs
  simp only [pinOut] at hpc hd ho hc
  subst hpc hd ho
  constructor
  · intro t ht
    iterate 4 (
      rcases t with _ | t
      · simp [runF_zero]
      lane_step [swdHost_words, hvld])
    omega
  · iterate 3 (lane_step [swdHost_words, hvld])
    simp [runF_zero, swdPar, pinOut, hc]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- **One data byte.** At the data loop with a token in the FIFO: for 77 cycles SWDIO stays
    released (only SWCLK driven) and SWCLK follows `swdCellClk` (eight 9-cycle cells). Bit `j`
    is sampled on cycle `3 + 9j`, in the low phase before the cell's rising edge; if the samples
    are `d` (LSB first), the lane publishes `d` on cycle 76, its only `hostTxVld` pulse. On cycle
    77 it is back at the data loop with `k - 1` bytes left, or at `ptok` if that was the last. -/
theorem swd_data_byte (d k : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : swdData k s)
    (hvld : (inp 0).hostRxVld = 1#1)
    (hbits : ∀ j, j < 8 → pinIn (inp (3 + 9 * j)) 0 = BitVec.extractLsb' j 1 d) :
    (∀ t, t ≤ 77 →
      (runF (romOf swdHost) inp s t).outOe = 2#4 ∧
      swclk (runF (romOf swdHost) inp s t) = swdCellClk t ∧
      (1 ≤ t → (runF (romOf swdHost) inp s t).hostTxVld = if t = 76 then 1#1 else 0#1)) ∧
    (runF (romOf swdHost) inp s 76).hostTx = d ∧
    (if k - 1#8 = 0#8 then swdPar (runF (romOf swdHost) inp s 77)
     else swdData (k - 1#8) (runF (romOf swdHost) inp s 77)) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hk, ho, hc⟩ := hs
  simp only [pinOut] at hpc hd hk ho hc
  subst hpc hd hk ho
  have b0 := hbits 0 (by omega); have b1 := hbits 1 (by omega)
  have b2 := hbits 2 (by omega); have b3 := hbits 3 (by omega)
  have b4 := hbits 4 (by omega); have b5 := hbits 5 (by omega)
  have b6 := hbits 6 (by omega); have b7 := hbits 7 (by omega)
  simp only [pinIn, Nat.reduceMul, Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    iterate 78 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, swdCellClk, hc] <;> plumb_bv_bits_all
      lane_step [swdHost_words, hvld])
    omega
  · iterate 76 (lane_step [swdHost_words, hvld])
    simp only [runF_zero]
    plumb_bv_bits_all
  · iterate 77 (lane_step [swdHost_words, hvld])
    by_cases hk : r2 - 1#8 = 0#8
    · simp [runF_zero, hk, swdPar, pinOut] <;> plumb_bv_bits_all
    · have hk' : (r2 - 1#8 != 0#8) = true := by simpa using hk
      simp [runF_zero, hk, hk', swdData, pinOut] <;> plumb_bv_bits_all

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **Parity bit.** At `ptok` with a token in the FIFO: SWDIO stays released, SWCLK is high on
    cycles `6 .. 10` only, the parity bit is sampled on cycle 3 (low phase), and on cycle 12 the
    lane is at `tail` with `r0 = parity << 7`. -/
theorem swd_parity (p : BitVec 1) (inp : Nat → LaneIn) (s : LaneState) (hs : swdPar s)
    (hvld : (inp 0).hostRxVld = 1#1) (hp : pinIn (inp 3) 0 = p) :
    (∀ t, t ≤ 12 →
      (runF (romOf swdHost) inp s t).outOe = 2#4 ∧
      swclk (runF (romOf swdHost) inp s t) = (if 6 ≤ t ∧ t < 11 then 1#1 else 0#1)) ∧
    swdTail (p ++ 0#7) (runF (romOf swdHost) inp s 12) := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, ho, hc⟩ := hs
  simp only [pinOut] at hpc hd ho hc
  subst hpc hd ho
  simp only [pinIn] at hp
  constructor
  · intro t ht
    iterate 13 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, hc] <;> plumb_bv_bits_all
      lane_step [swdHost_words, hvld])
    omega
  · iterate 12 (lane_step [swdHost_words, hvld])
    simp [runF_zero, swdTail, pinOut] <;> plumb_bv_bits_all

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **Closing turnaround.** At `tail` with `v` in `r0` and SWDIO released: SWCLK is high on
    cycles `3 .. 7` (the turnaround clock, SWDIO still released), falls on cycle 8 while SWDIO's
    value is set to 1, and only on cycle 9 is SWDIO driven again. The lane publishes `v` on cycle
    10 (its only `hostTxVld` pulse) and is back at the loop head on cycle 11 with SWDIO high. -/
theorem swd_tail (v : BitVec 8) (inp : Nat → LaneIn) (s : LaneState) (hs : swdTail v s) :
    (∀ t, t ≤ 11 →
      (runF (romOf swdHost) inp s t).outOe = (if t < 9 then 2#4 else 3#4) ∧
      swclk (runF (romOf swdHost) inp s t) = (if 3 ≤ t ∧ t < 8 then 1#1 else 0#1) ∧
      (8 ≤ t → swdio (runF (romOf swdHost) inp s t) = 1#1) ∧
      (1 ≤ t → (runF (romOf swdHost) inp s t).hostTxVld = if t = 10 then 1#1 else 0#1)) ∧
    (runF (romOf swdHost) inp s 10).hostTx = v ∧
    swdReady (runF (romOf swdHost) inp s 11) ∧ swdio (runF (romOf swdHost) inp s 11) = 1#1 := by
  obtain ⟨pc, r0, r1, r2, r3, op, oe, dl, ev, pi, cy, htx, hv⟩ := s
  obtain ⟨hpc, hd, hv0, ho, hc⟩ := hs
  simp only [pinOut] at hpc hd hv0 ho hc
  subst hpc hd hv0 ho
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    iterate 12 (
      rcases t with _ | t
      · simp [runF_zero, pinOut, hc] <;> plumb_bv_bits_all
      lane_step [swdHost_words])
    omega
  · iterate 10 (lane_step [swdHost_words])
    simp [runF_zero]
  · iterate 11 (lane_step [swdHost_words])
    simp [runF_zero, swdReady, pinOut] <;> plumb_bv_bits_all

-- ----------------------------------------------------------------------------
-- Whole read transaction
-- ----------------------------------------------------------------------------

private theorem bit_of_byte (v : BitVec 32) (i j : Nat) (hj : j < 8) :
    BitVec.extractLsb' j 1 (BitVec.extractLsb' (8 * i) 8 v) =
      BitVec.extractLsb' (8 * i + j) 1 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp [hj]

/-- `swd_data_byte` at absolute cycle `n`, for byte `i` of a 32-bit word. -/
private theorem swd_data_at (v : BitVec 32) (i : Nat) (k : BitVec 8) (inp : Nat → LaneIn)
    (s : LaneState) (n : Nat) (h : swdData k (runF (romOf swdHost) inp s n))
    (hvld : (inp n).hostRxVld = 1#1)
    (hbits : ∀ j, j < 8 → pinIn (inp (n + 3 + 9 * j)) 0 = BitVec.extractLsb' (8 * i + j) 1 v) :
    (∀ t, t ≤ 77 →
      (runF (romOf swdHost) inp s (n + t)).outOe = 2#4 ∧
      swclk (runF (romOf swdHost) inp s (n + t)) = swdCellClk t) ∧
    (runF (romOf swdHost) inp s (n + 76)).hostTx = BitVec.extractLsb' (8 * i) 8 v ∧
    (runF (romOf swdHost) inp s (n + 76)).hostTxVld = 1#1 ∧
    (if k - 1#8 = 0#8 then swdPar (runF (romOf swdHost) inp s (n + 77))
     else swdData (k - 1#8) (runF (romOf swdHost) inp s (n + 77))) := by
  have hb := swd_data_byte (BitVec.extractLsb' (8 * i) 8 v) k (fun j => inp (j + n)) _ h
    (by simpa using hvld)
    (by
      intro j hj
      rw [bit_of_byte v i j hj, show 3 + 9 * j + n = n + 3 + 9 * j by omega]
      exact hbits j hj)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [runF_add]
    exact ⟨(hb.1 t ht).1, (hb.1 t ht).2.1⟩
  · rw [runF_add]; exact hb.2.1
  · rw [runF_add]; simpa using (hb.1 76 (by omega)).2.2 (by omega)
  · rw [runF_add]; exact hb.2.2

set_option maxRecDepth 20000 in
/-- **SWD read transaction, the whole waveform.** At the loop head, with command `0` and request
    byte `req` in the FIFO, the target answering ACK OK (`1, 0, 0` sampled on cycles 92, 101,
    110), data word `v` (bit `n`, LSB first, sampled on cycle `127 + 77 (n / 8) + 9 (n % 8)`)
    and parity `p` (sampled on cycle 435), and each token there when the lane asks for it
    (cycles `124 + 77 i`): every one of the 456 cycles is accounted for.

    - Cycles `0 .. 5`: the command is read, outputs unchanged.
    - Cycles `5 .. 80` (`swd_write_byte`): SWDIO and SWCLK driven, SWCLK in eight 9-cycle cells,
      SWDIO carries bit `j` of `req` on cycles `9 + 9j .. 17 + 9j` (and keeps its value before).
    - Cycles `80 .. 123` (`swd_turnaround_ack`): SWDIO keeps the park bit until cycle 83, when it
      is released; turnaround clock high on `86 .. 90`; ACK cells; `ACK << 5 = 0x20` published
      on cycle 120.
    - Cycles `124 .. 432`: SWDIO released, four runs of eight cells; byte `i` of `v` published on
      cycle `200 + 77 i`.
    - Cycles `432 .. 444`: parity cell (SWCLK high on `438 .. 442`), SWDIO released.
    - Cycles `444 .. 455`: turnaround clock high on `447 .. 451` with SWDIO released, SWCLK low on
      452 with SWDIO's value set to 1, SWDIO driven from 453; `p << 7` published on 454.
    - Cycle 455: back at the loop head, SWDIO driven high. -/
theorem swd_read_frame (req : BitVec 8) (v : BitVec 32) (p : BitVec 1) (inp : Nat → LaneIn)
    (s : LaneState) (hs : swdReady s)
    (hcmd : (inp 0).hostRx = 0#8) (hcmdv : (inp 0).hostRxVld = 1#1)
    (hreq : (inp 5).hostRx = req) (hreqv : (inp 5).hostRxVld = 1#1)
    (hack0 : pinIn (inp 92) 0 = 1#1) (hack1 : pinIn (inp 101) 0 = 0#1)
    (hack2 : pinIn (inp 110) 0 = 0#1)
    (htok : ∀ i, i ≤ 4 → (inp (124 + 77 * i)).hostRxVld = 1#1)
    (hdata : ∀ i, i < 4 → ∀ j, j < 8 →
      pinIn (inp (127 + 77 * i + 9 * j)) 0 = BitVec.extractLsb' (8 * i + j) 1 v)
    (hpar : pinIn (inp 435) 0 = p) :
    (∀ t, t ≤ 5 → (runF (romOf swdHost) inp s t).outPin = s.outPin ∧
                  (runF (romOf swdHost) inp s t).outOe = s.outOe) ∧
    (∀ t, t ≤ 75 →
      (runF (romOf swdHost) inp s (5 + t)).outOe = 3#4 ∧
      swclk (runF (romOf swdHost) inp s (5 + t)) = swdCellClk t ∧
      (t < 4 → swdio (runF (romOf swdHost) inp s (5 + t)) = swdio s) ∧
      (4 ≤ t → swdio (runF (romOf swdHost) inp s (5 + t)) = BitVec.extractLsb' ((t - 4) / 9) 1 req)) ∧
    (∀ t, t ≤ 43 →
      (runF (romOf swdHost) inp s (80 + t)).outOe = swdTrnOe t ∧
      swclk (runF (romOf swdHost) inp s (80 + t)) = swdAckClk t ∧
      swdio (runF (romOf swdHost) inp s (80 + t)) = BitVec.extractLsb' 7 1 req) ∧
    (runF (romOf swdHost) inp s 120).hostTx = 0x20#8 ∧
    (∀ i, i < 4 → ∀ t, t ≤ 77 →
      (runF (romOf swdHost) inp s (124 + 77 * i + t)).outOe = 2#4 ∧
      swclk (runF (romOf swdHost) inp s (124 + 77 * i + t)) = swdCellClk t) ∧
    (∀ i, i < 4 →
      (runF (romOf swdHost) inp s (200 + 77 * i)).hostTx = BitVec.extractLsb' (8 * i) 8 v ∧
      (runF (romOf swdHost) inp s (200 + 77 * i)).hostTxVld = 1#1) ∧
    (∀ t, t ≤ 12 →
      (runF (romOf swdHost) inp s (432 + t)).outOe = 2#4 ∧
      swclk (runF (romOf swdHost) inp s (432 + t)) = (if 6 ≤ t ∧ t < 11 then 1#1 else 0#1)) ∧
    (∀ t, t ≤ 11 →
      (runF (romOf swdHost) inp s (444 + t)).outOe = (if t < 9 then 2#4 else 3#4) ∧
      swclk (runF (romOf swdHost) inp s (444 + t)) = (if 3 ≤ t ∧ t < 8 then 1#1 else 0#1) ∧
      (8 ≤ t → swdio (runF (romOf swdHost) inp s (444 + t)) = 1#1)) ∧
    (runF (romOf swdHost) inp s 454).hostTx = p ++ 0#7 ∧
    swdReady (runF (romOf swdHost) inp s 455) ∧ swdio (runF (romOf swdHost) inp s 455) = 1#1 := by
  -- command
  obtain ⟨hc0, s5⟩ := swd_read_cmd inp s hs hcmd hcmdv
  -- request byte
  have w := swd_write_byte req 1#8 0#8 (fun k => inp (k + 5)) _ s5 (by simpa using hreq)
    (by simpa using hreqv)
  have s80 : swdByteDone 1#8 0#8 (runF (romOf swdHost) inp s 80) := by
    rw [show (80 : Nat) = 5 + 75 from rfl, runF_add]; exact w.2
  have hpark : swdio (runF (romOf swdHost) inp s 80) = BitVec.extractLsb' 7 1 req := by
    rw [show (80 : Nat) = 5 + 75 from rfl, runF_add]; exact (w.1 75 (by omega)).2.2.2 (by omega)
  -- turnaround + ACK
  have a := swd_turnaround_ack 1#1 0#1 0#1 (fun k => inp (k + 80)) _ s80
    (by simpa using hack0) (by simpa using hack1) (by simpa using hack2)
  have s123 : swdAckOk (runF (romOf swdHost) inp s 123) := by
    rw [show (123 : Nat) = 80 + 43 from rfl, runF_add]
    obtain ⟨_, _, hpc, hd, _, ho, hc⟩ := a
    exact ⟨by simpa using hpc, hd, ho, hc⟩
  have s124 : swdData 4#8 (runF (romOf swdHost) inp s 124) := by
    rw [show (124 : Nat) = 123 + 1 from rfl, runF_add]
    exact (swd_ack_ok _ _ s123).2.2
  -- data bytes
  have hd := fun (i : Nat) (hi : i < 4) (j : Nat) (hj : j < 8) =>
    (show pinIn (inp (124 + 77 * i + 3 + 9 * j)) 0 = BitVec.extractLsb' (8 * i + j) 1 v by
      rw [show 124 + 77 * i + 3 + 9 * j = 127 + 77 * i + 9 * j by omega]; exact hdata i hi j hj)
  have D0 := swd_data_at v 0 4#8 inp s 124 s124 (htok 0 (by omega)) (hd 0 (by omega))
  have s201 : swdData 3#8 (runF (romOf swdHost) inp s 201) := by
    have := D0.2.2.2; simp at this; exact this
  have D1 := swd_data_at v 1 3#8 inp s 201 s201 (htok 1 (by omega)) (hd 1 (by omega))
  have s278 : swdData 2#8 (runF (romOf swdHost) inp s 278) := by
    have := D1.2.2.2; simp at this; exact this
  have D2 := swd_data_at v 2 2#8 inp s 278 s278 (htok 2 (by omega)) (hd 2 (by omega))
  have s355 : swdData 1#8 (runF (romOf swdHost) inp s 355) := by
    have := D2.2.2.2; simp at this; exact this
  have D3 := swd_data_at v 3 1#8 inp s 355 s355 (htok 3 (by omega)) (hd 3 (by omega))
  have s432 : swdPar (runF (romOf swdHost) inp s 432) := by
    have := D3.2.2.2; simp at this; exact this
  -- parity
  have P := swd_parity p (fun k => inp (k + 432)) _ s432 (by simpa using htok 4 (by omega))
    (by simpa using hpar)
  have s444 : swdTail (p ++ 0#7) (runF (romOf swdHost) inp s 444) := by
    rw [show (444 : Nat) = 432 + 12 from rfl, runF_add]; exact P.2
  -- closing turnaround
  have T := swd_tail (p ++ 0#7) (fun k => inp (k + 444)) _ s444
  refine ⟨hc0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [runF_add]
    obtain ⟨h1, h2, h3, h4⟩ := w.1 t ht
    refine ⟨h1, h2, ?_, h4⟩
    intro h; rw [h3 h]; simp only [pinOut]; rw [(hc0 5 (by omega)).1]
  · intro t ht
    rw [runF_add]
    obtain ⟨h1, h2, h3, _⟩ := a.1 t ht
    exact ⟨h1, h2, h3.trans hpark⟩
  · rw [show (120 : Nat) = 80 + 40 from rfl, runF_add]
    rw [a.2.1]; decide
  · intro i hi t ht
    rcases i with _ | _ | _ | _ | i
    · simpa using D0.1 t ht
    · simpa using D1.1 t ht
    · simpa using D2.1 t ht
    · simpa using D3.1 t ht
    · omega
  · intro i hi
    rcases i with _ | _ | _ | _ | i
    · simpa using And.intro D0.2.1 D0.2.2.1
    · simpa using And.intro D1.2.1 D1.2.2.1
    · simpa using And.intro D2.2.1 D2.2.2.1
    · simpa using And.intro D3.2.1 D3.2.2.1
    · omega
  · intro t ht
    rw [runF_add]; exact P.1 t ht
  · intro t ht
    rw [runF_add]
    obtain ⟨h1, h2, h3, _⟩ := T.1 t ht
    exact ⟨h1, h2, h3⟩
  · rw [show (454 : Nat) = 444 + 10 from rfl, runF_add]; exact T.2.1
  · rw [show (455 : Nat) = 444 + 11 from rfl, runF_add]; exact T.2.2

set_option maxRecDepth 20000 in
/-- **SWD read transaction, ACK not OK** (WAIT, FAULT, or no target: the line floats high and
    reads `111`). Same request and turnaround as `swd_read_frame`; the ACK bits sampled on cycles
    92, 101, 110 are published as `ACK << 5` on cycle 120; then no data phase: SWDIO stays
    released through one more turnaround clock (high on cycles `126 .. 130`), SWCLK falls on 131
    with SWDIO's value set to 1, SWDIO is driven from cycle 132, and the lane is back at the loop
    head on cycle 134 with SWDIO high (`ACK << 5` published again on 133). -/
theorem swd_read_fail (req : BitVec 8) (a0 a1 a2 : BitVec 1) (hbad : a2 ++ a1 ++ a0 ≠ 1#3)
    (inp : Nat → LaneIn) (s : LaneState) (hs : swdReady s)
    (hcmd : (inp 0).hostRx = 0#8) (hcmdv : (inp 0).hostRxVld = 1#1)
    (hreq : (inp 5).hostRx = req) (hreqv : (inp 5).hostRxVld = 1#1)
    (hack0 : pinIn (inp 92) 0 = a0) (hack1 : pinIn (inp 101) 0 = a1)
    (hack2 : pinIn (inp 110) 0 = a2) :
    (∀ t, t ≤ 75 →
      (runF (romOf swdHost) inp s (5 + t)).outOe = 3#4 ∧
      swclk (runF (romOf swdHost) inp s (5 + t)) = swdCellClk t ∧
      (4 ≤ t → swdio (runF (romOf swdHost) inp s (5 + t)) = BitVec.extractLsb' ((t - 4) / 9) 1 req)) ∧
    (∀ t, t ≤ 43 →
      (runF (romOf swdHost) inp s (80 + t)).outOe = swdTrnOe t ∧
      swclk (runF (romOf swdHost) inp s (80 + t)) = swdAckClk t) ∧
    (runF (romOf swdHost) inp s 120).hostTx = a2 ++ a1 ++ a0 ++ 0#5 ∧
    (∀ t, t ≤ 11 →
      (runF (romOf swdHost) inp s (123 + t)).outOe = (if t < 9 then 2#4 else 3#4) ∧
      swclk (runF (romOf swdHost) inp s (123 + t)) = (if 3 ≤ t ∧ t < 8 then 1#1 else 0#1) ∧
      (8 ≤ t → swdio (runF (romOf swdHost) inp s (123 + t)) = 1#1)) ∧
    (runF (romOf swdHost) inp s 133).hostTx = a2 ++ a1 ++ a0 ++ 0#5 ∧
    swdReady (runF (romOf swdHost) inp s 134) ∧ swdio (runF (romOf swdHost) inp s 134) = 1#1 := by
  obtain ⟨_, s5⟩ := swd_read_cmd inp s hs hcmd hcmdv
  have w := swd_write_byte req 1#8 0#8 (fun k => inp (k + 5)) _ s5 (by simpa using hreq)
    (by simpa using hreqv)
  have s80 : swdByteDone 1#8 0#8 (runF (romOf swdHost) inp s 80) := by
    rw [show (80 : Nat) = 5 + 75 from rfl, runF_add]; exact w.2
  have a := swd_turnaround_ack a0 a1 a2 (fun k => inp (k + 80)) _ s80
    (by simpa using hack0) (by simpa using hack1) (by simpa using hack2)
  have s123 : swdTail (a2 ++ a1 ++ a0 ++ 0#5) (runF (romOf swdHost) inp s 123) := by
    rw [show (123 : Nat) = 80 + 43 from rfl, runF_add]
    obtain ⟨_, _, hpc, hd, hr0, ho, hc⟩ := a
    exact ⟨by simpa [hbad] using hpc, hd, hr0, ho, hc⟩
  have T := swd_tail _ (fun k => inp (k + 123)) _ s123
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [runF_add]
    obtain ⟨h1, h2, _, h4⟩ := w.1 t ht
    exact ⟨h1, h2, h4⟩
  · intro t ht
    rw [runF_add]
    exact ⟨(a.1 t ht).1, (a.1 t ht).2.1⟩
  · rw [show (120 : Nat) = 80 + 40 from rfl, runF_add]; exact a.2.1
  · intro t ht
    rw [runF_add]
    obtain ⟨h1, h2, h3, _⟩ := T.1 t ht
    exact ⟨h1, h2, h3⟩
  · rw [show (133 : Nat) = 123 + 10 from rfl, runF_add]; exact T.2.1
  · rw [show (134 : Nat) = 123 + 11 from rfl, runF_add]; exact T.2.2

-- ----------------------------------------------------------------------------
-- Whole raw write
-- ----------------------------------------------------------------------------

private theorem ofNat8_ne (m : Nat) (h0 : 0 < m) (h1 : m < 256) : BitVec.ofNat 8 m ≠ 0#8 := by
  intro h
  have := congrArg BitVec.toNat h
  simp at this
  omega

private theorem ofNat8_sub (m : Nat) (h0 : 1 ≤ m) (h1 : m < 256) :
    BitVec.ofNat 8 m - 1#8 = BitVec.ofNat 8 (m - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

/-- **SWD raw write, a whole command.** At the loop head with command byte `n = bs.length`
    (`1 ≤ n ≤ 255`) and byte `i` of `bs` in the FIFO when the lane asks for it (cycle `4 + 76 i`):
    byte `i` is clocked out on cycles `4 + 76 i .. 79 + 76 i` exactly as in `swd_write_byte` (SWDIO
    and SWCLK driven, eight 9-cycle cells, bit `j` of `bs[i]` LSB first), and the lane is back at
    the loop head on cycle `76 n + 5`. So `8 n` bits go out at one bit per 9 cycles with a 4-cycle
    gap (SWCLK low) between bytes. -/
theorem swd_raw_frame (bs : List (BitVec 8)) (hn0 : 0 < bs.length) (hn1 : bs.length < 256)
    (inp : Nat → LaneIn) (s : LaneState) (hs : swdReady s)
    (hcmd : (inp 0).hostRx = BitVec.ofNat 8 bs.length) (hcmdv : (inp 0).hostRxVld = 1#1)
    (hin : ∀ i (h : i < bs.length),
      (inp (4 + 76 * i)).hostRx = bs[i] ∧ (inp (4 + 76 * i)).hostRxVld = 1#1) :
    (∀ i (h : i < bs.length), ∀ t, t ≤ 75 →
      (runF (romOf swdHost) inp s (4 + 76 * i + t)).outOe = 3#4 ∧
      swclk (runF (romOf swdHost) inp s (4 + 76 * i + t)) = swdCellClk t ∧
      (4 ≤ t → swdio (runF (romOf swdHost) inp s (4 + 76 * i + t)) =
        BitVec.extractLsb' ((t - 4) / 9) 1 bs[i])) ∧
    swdReady (runF (romOf swdHost) inp s (76 * bs.length + 5)) := by
  have hn : BitVec.ofNat 8 bs.length ≠ 0#8 := ofNat8_ne _ hn0 hn1
  -- the byte loop is reached with `n - i` bytes left before byte `i`
  have inv : ∀ i, i < bs.length →
      swdBytes (BitVec.ofNat 8 (bs.length - i)) (BitVec.ofNat 8 bs.length)
        (runF (romOf swdHost) inp s (4 + 76 * i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using (swd_raw_cmd _ hn inp s hs hcmd hcmdv).2
    | succ i ih =>
      intro hi
      have hb := swd_write_byte bs[i] _ _ (fun k => inp (k + (4 + 76 * i))) _ (ih (by omega))
        (by simpa using (hin i (by omega)).1) (by simpa using (hin i (by omega)).2)
      have hk : (BitVec.ofNat 8 (bs.length - i) - 1#8 != 0#8) = true := by
        rw [ofNat8_sub _ (by omega) (by omega)]
        simpa using ofNat8_ne (bs.length - i - 1) (by omega) (by omega)
      have hnext := (swd_write_next _ _ hk (fun k => inp (k + (4 + 76 * i + 75))) _ hb.2).2.2
      rw [← runF_add, ofNat8_sub _ (by omega) (by omega)] at hnext
      rw [← runF_add] at hnext
      rw [show 4 + 76 * (i + 1) = 4 + 76 * i + 75 + 1 by omega,
        show bs.length - (i + 1) = bs.length - i - 1 by omega]
      exact hnext
  constructor
  · intro i hi t ht
    have hb := swd_write_byte bs[i] _ _ (fun k => inp (k + (4 + 76 * i))) _ (inv i hi)
      (by simpa using (hin i hi).1) (by simpa using (hin i hi).2)
    rw [runF_add]
    obtain ⟨h1, h2, _, h4⟩ := hb.1 t ht
    exact ⟨h1, h2, h4⟩
  · have hl := inv (bs.length - 1) (by omega)
    rw [show bs.length - (bs.length - 1) = 1 by omega] at hl
    have hb := swd_write_byte bs[bs.length - 1] _ _
      (fun k => inp (k + (4 + 76 * (bs.length - 1)))) _ hl
      (by simpa using (hin _ (by omega)).1) (by simpa using (hin _ (by omega)).2)
    have hd := (swd_write_done _ hn
      (fun k => inp (k + (4 + 76 * (bs.length - 1) + 75))) _ hb.2).2
    rw [← runF_add, ← runF_add] at hd
    rw [show 76 * bs.length + 5 = 4 + 76 * (bs.length - 1) + 75 + 2 by omega]
    exact hd

end Plumb.Proofs
