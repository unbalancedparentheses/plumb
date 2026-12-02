import Std.Tactic.BVDecide
import Plumb.Firmware.Stretch

namespace Plumb.Proofs.Stretch

open Plumb.Spec Plumb.Firmware

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

abbrev ethTx := romOf ethStreamTxWords

/-- A lane + codec state with no pending delay, written out field by field. -/
def lcAt (pc : BitVec 6) (r0 r1 r2 r3 : BitVec 8) (op oe : BitVec 4) (cy : BitVec 1)
    (ht : BitVec 8) (crc poly : BitVec 32) (mode : BitVec 4) (nz : BitVec 1) (oc : BitVec 3)
    (lo sr rx c32 : BitVec 1) : LC :=
  ⟨{ pc := pc, r0 := r0, r1 := r1, r2 := r2, r3 := r3, outPin := op, outOe := oe, delay := 0#8,
     evtOut := 0#4, prevInPin := 0#4, carry := cy, hostTx := ht, hostTxVld := 0#1 },
   { crc := crc, poly := poly, mode := mode, nrziState := nz, onesCnt := oc, lastOut := lo,
     stuffReq := sr, rxNrzi := rx, crc32En := c32, pad := 0#4 }⟩

/-- IEEE 802.3 Manchester half-bits on (TX-, TX+): first half carries `~b`, second `b`. -/
def manchFirst (b : BitVec 1) : BitVec 2 := b ++ ~~~b
def manchSecond (b : BitVec 1) : BitVec 2 := ~~~b ++ b

theorem sub_one_ne_zero (r : BitVec 8) (h : r ≠ 1#8) : r - 1#8 ≠ 0#8 := by
  intro h'; apply h; bv_omega

/-- `SETPIN v, 0x3` leaves pins 0 and 1 equal to the low bits of `v`. -/
theorem pins_low (op v : BitVec 4) :
    BitVec.extractLsb' 0 2 (op &&& 12#4 ||| v) = BitVec.extractLsb' 0 2 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb']
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

macro "lc_simp" : tactic => `(tactic| simp [*, runLC, stepLC, ite_eq_right_iff, ethTx, romOf, ethStreamTxWords,
    laneCodecReq, stepLane, stepCodec, lcAt, pins2, manchFirst, manchSecond, pins_low,
    Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN,
    Op.JMP, Op.DJNZ, Op.WAITR, Op.EVTOUT, Op.WAITEVT, Op.CODEC, Op.HOST_IO,
    AluSub.MOV, AluSub.ADD, AluSub.SUB, AluSub.AND, AluSub.OR, AluSub.XOR, AluSub.INC,
    AluSub.DEC, AluSub.SHL, AluSub.SHR, AluSub.SHLC, AluSub.SHRC, AluSub.NOT, AluSub.CMPEQ,
    AluSub.CMPLT, AluSub.SETC,
    CodecCmd.RESET, CodecCmd.POLY_LO, CodecCmd.POLY_HI, CodecCmd.MODE, CodecCmd.FEED,
    CodecCmd.CRC_LO, CodecCmd.CRC_HI, CodecCmd.NRZI_DEC, CodecCmd.STUFF_BIT, CodecCmd.CRC_RAW,
    CodecCmd.POLY_B2, CodecCmd.POLY_B3, CodecCmd.CRC_B2, CodecCmd.CRC_B3, CodecCmd.RESET_32,
    getReg, setReg])

theorem bit_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by bv_omega

/-- **Ethernet TX, one data bit.** Start the shipped transmitter at `bit_loop` with any byte in
`r0`, any bit count other than 1 in `r1`, and the codec in Manchester mode at the start of a bit.
Let `b` be bit 0 of `r0`. Then the line pins hold their previous value for 4 cycles, carry the
first Manchester half of `b` for exactly 25 cycles (4..28), then the second half from cycle 29 on;
the output enables never change; and after exactly 50 cycles (10 Mbit/s at 50 MHz) the lane is back
at `bit_loop` with `r0` shifted right, `r1` decremented, and the codec CRC advanced by exactly one
step on `b`, Manchester phase restored. -/
theorem eth_tx_data_bit (r0 r1 r2 r3 : BitVec 8) (op oe : BitVec 4) (cy : BitVec 1)
    (ht : BitVec 8) (crc poly : BitVec 32) (oc : BitVec 3) (lo sr rx c32 : BitVec 1)
    (hrx : BitVec 8) (hv : BitVec 1) (hk : r1 ≠ 1#8) :
    (∀ j, j ≤ 3 → pins2 (runLC ethTx hrx hv j (lcAt 8#6 r0 r1 r2 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)) = BitVec.extractLsb' 0 2 op) ∧
    (∀ j, 4 ≤ j → j ≤ 28 → pins2 (runLC ethTx hrx hv j (lcAt 8#6 r0 r1 r2 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)) = manchFirst (BitVec.extractLsb' 0 1 r0)) ∧
    (∀ j, 29 ≤ j → j ≤ 50 → pins2 (runLC ethTx hrx hv j (lcAt 8#6 r0 r1 r2 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)) = manchSecond (BitVec.extractLsb' 0 1 r0)) ∧
    (∀ j, j ≤ 50 → (runLC ethTx hrx hv j (lcAt 8#6 r0 r1 r2 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)).lane.outOe = oe) ∧
    ∃ op' cy' oc' lo' sr' r3',
      runLC ethTx hrx hv 50 (lcAt 8#6 r0 r1 r2 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32) =
        lcAt 8#6 (0#1 ++ BitVec.extractLsb' 1 7 r0) (r1 - 1#8) r2 r3' op' oe cy' ht
          (crcStepMode crc poly (BitVec.extractLsb' 0 1 r0) c32) poly 8#4 1#1 oc' lo' sr' rx c32 := by
  have hk' := sub_one_ne_zero r1 hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> lc_simp
  · intro j hj1 hj2; rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> rcases (by omega : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lc_simp
  · intro j hj1 hj2; rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> rcases (by omega : j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 ∨ j = 50) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lc_simp
  · intro j hj; rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 ∨ j = 50) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lc_simp
  · rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> lc_simp

/-- **Ethernet TX, last bit of a byte, next byte waiting.** As `eth_tx_data_bit`, for the last
bit (`r1 = 1`) of a streamed frame byte (`r2 = 0`) while the host FIFO holds a byte `hrx`: the bit
has the same two 25-cycle halves, and after exactly 50 cycles the lane is back at `bit_loop` with
the FIFO byte in `r0` and 8 bits to go. No cycle is lost between bytes. -/
theorem eth_tx_last_bit_next_byte (r0 r3 : BitVec 8) (op oe : BitVec 4) (cy : BitVec 1)
    (ht : BitVec 8) (crc poly : BitVec 32) (oc : BitVec 3) (lo sr rx c32 : BitVec 1)
    (hrx : BitVec 8) :
    (∀ j, j ≤ 3 → pins2 (runLC ethTx hrx 1#1 j (lcAt 8#6 r0 1#8 0#8 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)) = BitVec.extractLsb' 0 2 op) ∧
    (∀ j, 4 ≤ j → j ≤ 28 → pins2 (runLC ethTx hrx 1#1 j (lcAt 8#6 r0 1#8 0#8 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)) = manchFirst (BitVec.extractLsb' 0 1 r0)) ∧
    (∀ j, 29 ≤ j → j ≤ 50 → pins2 (runLC ethTx hrx 1#1 j (lcAt 8#6 r0 1#8 0#8 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)) = manchSecond (BitVec.extractLsb' 0 1 r0)) ∧
    (∀ j, j ≤ 50 → (runLC ethTx hrx 1#1 j (lcAt 8#6 r0 1#8 0#8 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)).lane.outOe = oe) ∧
    ∃ op' cy' oc' lo' sr' r3',
      runLC ethTx hrx 1#1 50 (lcAt 8#6 r0 1#8 0#8 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32) =
        lcAt 8#6 hrx 8#8 0#8 r3' op' oe cy' ht
          (crcStepMode crc poly (BitVec.extractLsb' 0 1 r0) c32) poly 8#4 1#1 oc' lo' sr' rx c32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> lc_simp
  · intro j hj1 hj2; rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> rcases (by omega : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lc_simp
  · intro j hj1 hj2; rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> rcases (by omega : j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 ∨ j = 50) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lc_simp
  · intro j hj; rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 ∨ j = 50) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lc_simp
  · rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> lc_simp

/-- **Ethernet TX, end of frame.** On the last bit of a frame byte with the host FIFO empty, the
bit's halves are as usual, but the lane drives the line only through cycle 52 (24 cycles of the
second half), raises event 3 (`evtOut = 8`) on cycle 37 only, releases both line pins at cycle 53,
and then sits in its `done` loop (`pc = 49`). -/
theorem eth_tx_frame_end (r0 r3 : BitVec 8) (op oe : BitVec 4) (cy : BitVec 1)
    (ht : BitVec 8) (crc poly : BitVec 32) (oc : BitVec 3) (lo sr rx c32 : BitVec 1)
    (hrx : BitVec 8) :
    (∀ j, 4 ≤ j → j ≤ 28 → pins2 (runLC ethTx hrx 0#1 j (lcAt 8#6 r0 1#8 0#8 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)) = manchFirst (BitVec.extractLsb' 0 1 r0)) ∧
    (∀ j, 29 ≤ j → j ≤ 53 → pins2 (runLC ethTx hrx 0#1 j (lcAt 8#6 r0 1#8 0#8 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)) = manchSecond (BitVec.extractLsb' 0 1 r0)) ∧
    (∀ j, j ≤ 52 → (runLC ethTx hrx 0#1 j (lcAt 8#6 r0 1#8 0#8 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)).lane.outOe = oe) ∧
    (runLC ethTx hrx 0#1 53 (lcAt 8#6 r0 1#8 0#8 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)).lane.outOe = oe &&& 12#4 ∧
    (∀ j, j ≤ 53 → (runLC ethTx hrx 0#1 j (lcAt 8#6 r0 1#8 0#8 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32)).lane.evtOut = if j = 37 then 8#4 else 0#4) ∧
    ∃ op' cy' oc' lo' sr' r3',
      runLC ethTx hrx 0#1 53 (lcAt 8#6 r0 1#8 0#8 r3 op oe cy ht crc poly 8#4 1#1 oc lo sr rx c32) =
        lcAt 49#6 hrx 1#8 0#8 r3' op' (oe &&& 12#4) cy' ht
          (crcStepMode crc poly (BitVec.extractLsb' 0 1 r0) c32) poly 8#4 1#1 oc' lo' sr' rx c32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj1 hj2; rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> rcases (by omega : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lc_simp
  · intro j hj1 hj2; rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> rcases (by omega : j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lc_simp
  · intro j hj; rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 ∨ j = 50 ∨ j = 51 ∨ j = 52) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lc_simp
  · rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> lc_simp
  · intro j hj; rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lc_simp
  · rcases bit_cases (BitVec.extractLsb' 0 1 r0) with hb | hb <;> lc_simp

/-- The `done` loop: once the TX lane reaches `pc = 49` with no delay pending, it stays there
forever and never changes its pins, output enables, events or the codec. -/
theorem eth_tx_done_forever (r0 r1 r2 r3 : BitVec 8) (op oe : BitVec 4) (cy : BitVec 1)
    (ht : BitVec 8) (crc poly : BitVec 32) (md : BitVec 4) (nz : BitVec 1) (oc : BitVec 3)
    (lo sr rx c32 : BitVec 1) (hrx : BitVec 8) (hv : BitVec 1) (n : Nat) :
    runLC ethTx hrx hv n (lcAt 49#6 r0 r1 r2 r3 op oe cy ht crc poly md nz oc lo sr rx c32) =
      lcAt 49#6 r0 r1 r2 r3 op oe cy ht crc poly md nz oc lo sr rx c32 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : stepLC ethTx hrx hv (lcAt 49#6 r0 r1 r2 r3 op oe cy ht crc poly md nz oc lo sr rx c32) =
        lcAt 49#6 r0 r1 r2 r3 op oe cy ht crc poly md nz oc lo sr rx c32 := by lc_simp
    simp only [runLC, h1, ih]

end Plumb.Proofs.Stretch
