import Std.Tactic.BVDecide
import LambdaHDL
import Plumb.Spec.Codec
import Plumb.RTL.Codec
import Plumb.Proofs.BitLemmas

/-!
# Machine-Checked LambdaHDL Proofs for Shared 32-Bit CRC / LFSR / Line-Codec (`Plumb.Proofs.CodecProofs`)

Zero `sorry`s. Everything on the refinement path (`codecStepExpr_eq_spec`, `plumbCodecMod_eq_spec`,
the pack/unpack lemmas) is kernel-checked: no `bv_decide`. The two universal CRC residue theorems
(4, 5) still close with `bv_decide` and so also trust `Lean.ofReduceBool`. Proves:
1. `packCodec` / `unpackCodec` exact 80-bit bijection.
2. `nrzi_decode_encode`: NRZI decode is the exact left inverse of NRZI encode.
3. `usb_crc5_zero_token`: USB 1.1 CRC5 exact token checksum & residue.
4. `usb_crc16_universal_residue`: For ALL 65,536 16-bit remainders, appending `~rem` yields `0xB001`.
5. `eth_crc32_universal_residue`: For **ALL 4,294,967,296 (`2^32`)** 32-bit remainders, appending `~rem`
   through IEEE 802.3 Ethernet polynomial `0xEDB88320` ALWAYS yields the exact magic residue `0xDEBB20E3`!
6. `usb_bitstuff_after_six_ones`: 6 consecutive `1`s assert `stuffReq = 1`; `STUFF_BIT` preserves `crc`.
7. `manchester_codec_two_step`: Two `CODEC_FEED` steps in Manchester mode emit `(~~~b, b)` and restore phase.
8. `manchester_crc32_single_step`: Two `CODEC_FEED` steps in 10BASE-T Manchester + CRC-32 mode emit exact
   IEEE 802.3 `(~~~b, b)` AND advance `crc` by **exactly one** `crcStep32` (never double-stepping!).
9. `codecStepExpr_eq_spec`: `LambdaHDL` `codecStepExpr.opt` matches `stepCodecBits` for ALL inputs!
10. `plumbCodecMod_eq_spec`: **Sequential induction over `∀ t : Nat`** on `LambdaHDL.stepModule plumbCodecMod`!
-/

namespace Plumb.Proofs

open LambdaHDL
open Plumb.Spec
open Plumb.RTL

/-- Packing then unpacking an 80-bit `CodecState` recovers the exact state. -/
theorem unpackCodec_packCodec (c : CodecState) :
    unpackCodec (packCodec c) = c := by
  cases c
  simp only [unpackCodec, packCodec, CodecState.mk.injEq]
  refine ⟨by plumb_bv_bits_all, by plumb_bv_bits_all, by plumb_bv_bits_all, by plumb_bv_bits_all, by plumb_bv_bits_all,
          by plumb_bv_bits_all, by plumb_bv_bits_all, by plumb_bv_bits_all, by plumb_bv_bits_all, by plumb_bv_bits_all⟩

/-- Unpacking then packing any 80-bit vector is the identity. -/
theorem packCodec_unpackCodec (v : BitVec 80) :
    packCodec (unpackCodec v) = v := by
  unfold packCodec unpackCodec
  plumb_bv_bits_all

/-- NRZI decode is the exact left inverse of NRZI encode for all previous states and bits. -/
theorem nrzi_decode_encode (prev bit : BitVec 1) :
    nrziDecodeBit prev (nrziEncodeBit prev bit) = bit := by
  unfold nrziDecodeBit nrziEncodeBit
  have hp : prev = 0#1 ∨ prev = 1#1 := by bv_omega
  have hb : bit = 0#1 ∨ bit = 1#1 := by bv_omega
  rcases hp with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Feed `n` LSB-first bits of `val` into `crcStep1`. -/
def crcFeedBits (crc poly : BitVec 16) : (n : Nat) → BitVec n → BitVec 16
  | 0, _ => crc
  | n + 1, v =>
    let b  := BitVec.extractLsb' 0 1 v
    let v' := BitVec.extractLsb' 1 n v
    crcFeedBits (crcStep1 crc poly b) poly n v'

/-- USB 1.1 CRC5 (`poly=0x0014`, `init=0x001F`) on 11-bit zero token yields `0x02`, residue `0x06`. -/
theorem usb_crc5_zero_token :
    let rem := crcFeedBits 0x001F#16 0x0014#16 11 0#11
    let txCrc5 := BitVec.extractLsb' 0 5 (~~~rem)
    let residue := crcFeedBits rem 0x0014#16 5 txCrc5
    txCrc5 = 0x02#5 ∧ residue = 0x0006#16 := by
  decide

/-- Linear 16-bit USB CRC16 residue feeder (feeds all 16 complemented bits LSB-first). -/
def crcFeed16Inv (rem poly : BitVec 16) : BitVec 16 :=
  let c0  := crcStep1 rem poly (BitVec.extractLsb' 0  1 (~~~rem))
  let c1  := crcStep1 c0  poly (BitVec.extractLsb' 1  1 (~~~rem))
  let c2  := crcStep1 c1  poly (BitVec.extractLsb' 2  1 (~~~rem))
  let c3  := crcStep1 c2  poly (BitVec.extractLsb' 3  1 (~~~rem))
  let c4  := crcStep1 c3  poly (BitVec.extractLsb' 4  1 (~~~rem))
  let c5  := crcStep1 c4  poly (BitVec.extractLsb' 5  1 (~~~rem))
  let c6  := crcStep1 c5  poly (BitVec.extractLsb' 6  1 (~~~rem))
  let c7  := crcStep1 c6  poly (BitVec.extractLsb' 7  1 (~~~rem))
  let c8  := crcStep1 c7  poly (BitVec.extractLsb' 8  1 (~~~rem))
  let c9  := crcStep1 c8  poly (BitVec.extractLsb' 9  1 (~~~rem))
  let c10 := crcStep1 c9  poly (BitVec.extractLsb' 10 1 (~~~rem))
  let c11 := crcStep1 c10 poly (BitVec.extractLsb' 11 1 (~~~rem))
  let c12 := crcStep1 c11 poly (BitVec.extractLsb' 12 1 (~~~rem))
  let c13 := crcStep1 c12 poly (BitVec.extractLsb' 13 1 (~~~rem))
  let c14 := crcStep1 c13 poly (BitVec.extractLsb' 14 1 (~~~rem))
  crcStep1 c14 poly (BitVec.extractLsb' 15 1 (~~~rem))

/-- Universal USB 1.1 CRC16 Residue Theorem (all 65,536 remainders → `0xB001`). -/
theorem usb_crc16_universal_residue (rem : BitVec 16) :
    crcFeed16Inv rem 0xA001#16 = 0xB001#16 := by
  unfold crcFeed16Inv crcStep1
  bv_decide

/-- Linear 32-bit IEEE 802.3 Ethernet CRC-32 residue feeder (feeds all 32 complemented bits LSB-first). -/
def crcFeed32Inv (rem poly : BitVec 32) : BitVec 32 :=
  let tx := ~~~rem
  let c0  := crcStep32 rem poly (BitVec.extractLsb' 0  1 tx)
  let c1  := crcStep32 c0  poly (BitVec.extractLsb' 1  1 tx)
  let c2  := crcStep32 c1  poly (BitVec.extractLsb' 2  1 tx)
  let c3  := crcStep32 c2  poly (BitVec.extractLsb' 3  1 tx)
  let c4  := crcStep32 c3  poly (BitVec.extractLsb' 4  1 tx)
  let c5  := crcStep32 c4  poly (BitVec.extractLsb' 5  1 tx)
  let c6  := crcStep32 c5  poly (BitVec.extractLsb' 6  1 tx)
  let c7  := crcStep32 c6  poly (BitVec.extractLsb' 7  1 tx)
  let c8  := crcStep32 c7  poly (BitVec.extractLsb' 8  1 tx)
  let c9  := crcStep32 c8  poly (BitVec.extractLsb' 9  1 tx)
  let c10 := crcStep32 c9  poly (BitVec.extractLsb' 10 1 tx)
  let c11 := crcStep32 c10 poly (BitVec.extractLsb' 11 1 tx)
  let c12 := crcStep32 c11 poly (BitVec.extractLsb' 12 1 tx)
  let c13 := crcStep32 c12 poly (BitVec.extractLsb' 13 1 tx)
  let c14 := crcStep32 c13 poly (BitVec.extractLsb' 14 1 tx)
  let c15 := crcStep32 c14 poly (BitVec.extractLsb' 15 1 tx)
  let c16 := crcStep32 c15 poly (BitVec.extractLsb' 16 1 tx)
  let c17 := crcStep32 c16 poly (BitVec.extractLsb' 17 1 tx)
  let c18 := crcStep32 c17 poly (BitVec.extractLsb' 18 1 tx)
  let c19 := crcStep32 c18 poly (BitVec.extractLsb' 19 1 tx)
  let c20 := crcStep32 c19 poly (BitVec.extractLsb' 20 1 tx)
  let c21 := crcStep32 c20 poly (BitVec.extractLsb' 21 1 tx)
  let c22 := crcStep32 c21 poly (BitVec.extractLsb' 22 1 tx)
  let c23 := crcStep32 c22 poly (BitVec.extractLsb' 23 1 tx)
  let c24 := crcStep32 c23 poly (BitVec.extractLsb' 24 1 tx)
  let c25 := crcStep32 c24 poly (BitVec.extractLsb' 25 1 tx)
  let c26 := crcStep32 c25 poly (BitVec.extractLsb' 26 1 tx)
  let c27 := crcStep32 c26 poly (BitVec.extractLsb' 27 1 tx)
  let c28 := crcStep32 c27 poly (BitVec.extractLsb' 28 1 tx)
  let c29 := crcStep32 c28 poly (BitVec.extractLsb' 29 1 tx)
  let c30 := crcStep32 c29 poly (BitVec.extractLsb' 30 1 tx)
  crcStep32 c30 poly (BitVec.extractLsb' 31 1 tx)

/-- **Universal IEEE 802.3 Ethernet CRC-32 Magic Residue Theorem:**
    For **ALL 4,294,967,296 (`2^32`)** possible 32-bit remainders `rem`, appending the 32
    complemented FCS bits LSB-first through `poly = 0xEDB88320` ALWAYS yields `0xDEBB20E3`! -/
theorem eth_crc32_universal_residue (rem : BitVec 32) :
    crcFeed32Inv rem 0xEDB88320#32 = 0xDEBB20E3#32 := by
  unfold crcFeed32Inv crcStep32
  bv_decide

/-- `FEED` effect on the fields the stuffing logic reads and writes, for every codec state. -/
theorem feed_stuff_fields (c : CodecState) (d : BitVec 8) (b : BitVec 1) :
    let r := stepCodec true c CodecCmd.FEED d b
    let nextOnes := if b == 1#1 then (if c.onesCnt == 6#3 then 6#3 else c.onesCnt + 1#3) else 0#3
    r.1.mode = c.mode ∧ r.1.onesCnt = nextOnes ∧
    r.2.stuffReq = (if (BitVec.extractLsb' 2 1 c.mode == 1#1) && (nextOnes == 6#3) then 1#1 else 0#1) := by
  simp only [stepCodec, CodecCmd.FEED, CodecCmd.RESET, CodecCmd.RESET_32, CodecCmd.POLY_LO,
    CodecCmd.POLY_HI, CodecCmd.POLY_B2, CodecCmd.POLY_B3, CodecCmd.MODE]
  simp

theorem stuff_bit_general (c : CodecState) (d : BitVec 8) (b : BitVec 1) :
    let r := stepCodec true c CodecCmd.STUFF_BIT d b
    r.1.crc = c.crc ∧ r.1.nrziState = ~~~c.nrziState ∧ r.1.onesCnt = 0#3 ∧
    r.1.mode = c.mode ∧ r.2.stuffReq = 0#1 := by
  simp only [stepCodec, CodecCmd.FEED, CodecCmd.RESET, CodecCmd.RESET_32, CodecCmd.POLY_LO,
    CodecCmd.POLY_HI, CodecCmd.POLY_B2, CodecCmd.POLY_B3, CodecCmd.MODE, CodecCmd.NRZI_DEC,
    CodecCmd.STUFF_BIT]
  simp

/-- Bit-stuffing for every codec state: with stuffing enabled and the ones counter at zero
    (as after any 0 bit, a reset, or a stuff bit), six consecutive 1s raise `stuffReq` on the
    sixth bit and not before; `STUFF_BIT` then leaves the CRC unchanged, toggles the NRZI line
    and clears the counter. -/
theorem usb_bitstuff_after_six_ones (c0 : CodecState) (d : BitVec 8)
    (hen : BitVec.extractLsb' 2 1 c0.mode = 1#1) (h0 : c0.onesCnt = 0#3) :
    let s1 := stepCodec true c0   CodecCmd.FEED d 1#1
    let s2 := stepCodec true s1.1 CodecCmd.FEED d 1#1
    let s3 := stepCodec true s2.1 CodecCmd.FEED d 1#1
    let s4 := stepCodec true s3.1 CodecCmd.FEED d 1#1
    let s5 := stepCodec true s4.1 CodecCmd.FEED d 1#1
    let s6 := stepCodec true s5.1 CodecCmd.FEED d 1#1
    let s7 := stepCodec true s6.1 CodecCmd.STUFF_BIT d 0#1
    s1.2.stuffReq = 0#1 ∧ s2.2.stuffReq = 0#1 ∧ s3.2.stuffReq = 0#1 ∧ s4.2.stuffReq = 0#1 ∧
    s5.2.stuffReq = 0#1 ∧ s6.2.stuffReq = 1#1 ∧
    s7.1.crc = s6.1.crc ∧ s7.1.nrziState = ~~~s6.1.nrziState ∧ s7.1.onesCnt = 0#3 ∧
    s7.2.stuffReq = 0#1 := by
  dsimp only
  obtain ⟨m1, o1, s1⟩ := feed_stuff_fields c0 d 1#1
  generalize stepCodec true c0 CodecCmd.FEED d 1#1 = p1 at *
  obtain ⟨c1, r1⟩ := p1
  obtain ⟨m2, o2, s2⟩ := feed_stuff_fields c1 d 1#1
  generalize stepCodec true c1 CodecCmd.FEED d 1#1 = p2 at *
  obtain ⟨c2, r2⟩ := p2
  obtain ⟨m3, o3, s3⟩ := feed_stuff_fields c2 d 1#1
  generalize stepCodec true c2 CodecCmd.FEED d 1#1 = p3 at *
  obtain ⟨c3, r3⟩ := p3
  obtain ⟨m4, o4, s4⟩ := feed_stuff_fields c3 d 1#1
  generalize stepCodec true c3 CodecCmd.FEED d 1#1 = p4 at *
  obtain ⟨c4, r4⟩ := p4
  obtain ⟨m5, o5, s5⟩ := feed_stuff_fields c4 d 1#1
  generalize stepCodec true c4 CodecCmd.FEED d 1#1 = p5 at *
  obtain ⟨c5, r5⟩ := p5
  obtain ⟨m6, o6, s6⟩ := feed_stuff_fields c5 d 1#1
  generalize stepCodec true c5 CodecCmd.FEED d 1#1 = p6 at *
  obtain ⟨c6, r6⟩ := p6
  obtain ⟨k7, n7, o7, -, s7⟩ := stuff_bit_general c6 d 0#1
  generalize stepCodec true c6 CodecCmd.STUFF_BIT d 0#1 = p7 at *
  obtain ⟨c7, r7⟩ := p7
  simp only at *
  simp only [h0, hen, m1, m2, m3, m4, m5] at *
  simp_all (config := { decide := true })

/-- With stuffing disabled, the codec never requests a stuff bit. -/
theorem bitstuff_disabled_never (c : CodecState) (d : BitVec 8) (b : BitVec 1)
    (hdis : BitVec.extractLsb' 2 1 c.mode = 0#1) :
    (stepCodec true c CodecCmd.FEED d b).2.stuffReq = 0#1 := by
  obtain ⟨-, -, s⟩ := feed_stuff_fields c d b
  rw [s, hdis]; simp

/-- Hardware Manchester Encoding Theorem: two `CODEC_FEED` steps emit `(~~~b, b)` and restore phase. -/
theorem manchester_codec_two_step (b : BitVec 1) :
    let c0 : CodecState := { mode := 0x8#4, nrziState := 1#1 }
    let (c1, r1) := stepCodec true c0 CodecCmd.FEED 0#8 b
    let (c2, r2) := stepCodec true c1 CodecCmd.FEED 0#8 b
    r1.outBit = ~~~b ∧ r2.outBit = b ∧ c2.nrziState = 1#1 := by
  have hb : b = 0#1 ∨ b = 1#1 := by plumb_bv_bits_all
  rcases hb with rfl | rfl <;> decide

/-- **10BASE-T Ethernet Manchester + Hardware CRC-32 Single-Step Theorem:**
    For ALL 32-bit CRC states `crc`, ALL polynomials `poly`, and ALL data bits `b : BitVec 1`,
    calling `CODEC_FEED` twice in Manchester + CRC-32 mode emits exact IEEE 802.3 half-bits
    `(~~~b, b)`, restores phase `nrziState = 1`, AND advances `crc` by **EXACTLY ONE** `crcStep32`! -/
theorem manchester_crc32_single_step (crc poly : BitVec 32) (b : BitVec 1) :
    let c0 : CodecState := { crc := crc, poly := poly, mode := 0x8#4, nrziState := 1#1, crc32En := 1#1 }
    let (c1, r1) := stepCodec true c0 CodecCmd.FEED 0#8 b
    let (c2, r2) := stepCodec true c1 CodecCmd.FEED 0#8 b
    r1.outBit = ~~~b ∧ r2.outBit = b ∧ c2.nrziState = 1#1 ∧ c2.crc = crcStep32 crc poly b := by
  have hb : b = 0#1 ∨ b = 1#1 := by plumb_bv_bits_all
  rcases hb with rfl | rfl <;>
    (simp only [stepCodec, crcStepMode, crcStep32, CodecCmd.FEED, CodecCmd.RESET, CodecCmd.RESET_32,
                CodecCmd.POLY_LO, CodecCmd.POLY_HI, CodecCmd.POLY_B2, CodecCmd.POLY_B3, CodecCmd.MODE]
     refine ⟨by plumb_bv_bits_all, by plumb_bv_bits_all, by plumb_bv_bits_all, by plumb_bv_bits_all⟩)

/-- Pure-BitVec mirror of `codecStepExpr.eval` (definitionally equal by `rfl`!). -/
private def codecStepPure (v : Bool) (sb : BitVec 80) (cm : BitVec 4) (d : BitVec 8) (bi : BitVec 1) : BitVec 98 :=
  let crc       := BitVec.extractLsb' 0  32 sb
  let poly      := BitVec.extractLsb' 32 32 sb
  let mode      := BitVec.extractLsb' 64 4  sb
  let nrziState := BitVec.extractLsb' 68 1  sb
  let onesCnt   := BitVec.extractLsb' 69 3  sb
  let lastOut   := BitVec.extractLsb' 72 1  sb
  let stuffReq  := BitVec.extractLsb' 73 1  sb
  let rxNrzi    := BitVec.extractLsb' 74 1  sb
  let crc32En   := BitVec.extractLsb' 75 1  sb
  let pad       := BitVec.extractLsb' 76 4  sb
  let crcLo := BitVec.extractLsb' 0  8 crc
  let crcHi := BitVec.extractLsb' 8  8 crc
  let crcB2 := BitVec.extractLsb' 16 8 crc
  let crcB3 := BitVec.extractLsb' 24 8 crc
  let defaultResp := crcHi ++ crcLo ++ stuffReq ++ lastOut
  let upperResp   := crcB3 ++ crcB2 ++ stuffReq ++ lastOut
  let packSt (c p : BitVec 32) (m : BitVec 4) (ns : BitVec 1) (oc : BitVec 3) (lo sr rx c32 : BitVec 1) : BitVec 80 :=
    pad ++ c32 ++ rx ++ sr ++ lo ++ oc ++ ns ++ m ++ p ++ c
  let packRes (c : BitVec 32) (ob sr : BitVec 1) : BitVec 18 :=
    BitVec.extractLsb' 8 8 c ++ BitVec.extractLsb' 0 8 c ++ sr ++ ob
  let initCrc := if BitVec.extractLsb' 0 1 mode == 1#1 then 0x0000FFFF#32 else 0x0000001F#32
  let resetSt := packSt initCrc poly mode 1#1 0#3 1#1 0#1 1#1 0#1
  let resetOut := (crcHi ++ crcLo ++ 0#1 ++ 1#1) ++ resetSt
  let reset32St := packSt 0xFFFFFFFF#32 0xEDB88320#32 mode 1#1 0#3 1#1 0#1 1#1 1#1
  let reset32Out := (crcHi ++ crcLo ++ 0#1 ++ 1#1) ++ reset32St
  let polyLoSt := packSt crc (BitVec.extractLsb' 8 24 poly ++ d) mode nrziState onesCnt lastOut stuffReq rxNrzi crc32En
  let polyHiSt := packSt crc (BitVec.extractLsb' 16 16 poly ++ d ++ BitVec.extractLsb' 0 8 poly) mode nrziState onesCnt lastOut stuffReq rxNrzi crc32En
  let polyB2St := packSt crc (BitVec.extractLsb' 24 8 poly ++ d ++ BitVec.extractLsb' 0 16 poly) mode nrziState onesCnt lastOut stuffReq rxNrzi crc32En
  let polyB3St := packSt crc (d ++ BitVec.extractLsb' 0 24 poly) mode nrziState onesCnt lastOut stuffReq rxNrzi crc32En
  let modeSt   := packSt crc poly (BitVec.extractLsb' 0 4 d) nrziState onesCnt lastOut stuffReq rxNrzi crc32En
  let is32       := crc32En == 1#1
  let fb         := bi ^^^ BitVec.extractLsb' 0 1 crc
  let shifted : BitVec 32 := if is32 then (0#1 ++ BitVec.extractLsb' 1 31 crc) else (0#17 ++ BitVec.extractLsb' 1 15 crc)
  let effPoly : BitVec 32 := if is32 then poly else (0#16 ++ BitVec.extractLsb' 0 16 poly)
  let steppedCrc := if fb == 1#1 then shifted ^^^ effPoly else shifted
  let nrziEn   := BitVec.extractLsb' 1 1 mode == 1#1
  let stuffEn  := BitVec.extractLsb' 2 1 mode == 1#1
  let manchEn  := BitVec.extractLsb' 3 1 mode == 1#1
  let skipCrc  := ((BitVec.extractLsb' 1 1 mode == 0#1) && manchEn) && (nrziState == 0#1)
  let feedCrc  := if skipCrc then crc else steppedCrc
  let nextNrzi := if bi == 1#1 then nrziState else ~~~nrziState
  let feedBit  := if nrziEn then nextNrzi else if manchEn then bi ^^^ nrziState else bi
  let nextOnes := if bi == 1#1 then (if onesCnt == 6#3 then 6#3 else onesCnt + 1#3) else 0#3
  let reqBit   := if (stuffEn && (nextOnes == 6#3)) then 1#1 else 0#1
  let feedNs   := if nrziEn then nextNrzi else ~~~nrziState
  let feedSt   := packSt feedCrc poly mode feedNs nextOnes feedBit reqBit rxNrzi crc32En
  let feedOut  := packRes feedCrc feedBit reqBit ++ feedSt
  let decBit  := if bi == rxNrzi then 1#1 else 0#1
  let decSt   := packSt crc poly mode nrziState onesCnt decBit stuffReq bi crc32En
  let decOut  := (crcHi ++ crcLo ++ stuffReq ++ decBit) ++ decSt
  let stfNs  := ~~~nrziState
  let stfSt  := packSt crc poly mode stfNs 0#3 stfNs 0#1 rxNrzi crc32En
  let stfOut := (crcHi ++ crcLo ++ 0#1 ++ stfNs) ++ stfSt
  let rawBit := BitVec.extractLsb' 0 1 steppedCrc
  let rawSt  := packSt steppedCrc poly mode nrziState onesCnt rawBit stuffReq rxNrzi crc32En
  let rawOut := packRes steppedCrc rawBit stuffReq ++ rawSt
  let activeOut :=
    if cm == CodecCmd.RESET then resetOut
    else if cm == CodecCmd.RESET_32 then reset32Out
    else if cm == CodecCmd.POLY_LO then defaultResp ++ polyLoSt
    else if cm == CodecCmd.POLY_HI then defaultResp ++ polyHiSt
    else if cm == CodecCmd.POLY_B2 then defaultResp ++ polyB2St
    else if cm == CodecCmd.POLY_B3 then defaultResp ++ polyB3St
    else if cm == CodecCmd.MODE then defaultResp ++ modeSt
    else if cm == CodecCmd.FEED then feedOut
    else if cm == CodecCmd.NRZI_DEC then decOut
    else if cm == CodecCmd.STUFF_BIT then stfOut
    else if cm == CodecCmd.CRC_RAW then rawOut
    else if cm == CodecCmd.CRC_B2 then upperResp ++ sb
    else if cm == CodecCmd.CRC_B3 then upperResp ++ sb
    else defaultResp ++ sb
  if v then activeOut else defaultResp ++ sb

private theorem codecStepPure_eq_spec (v : Bool) (sb : BitVec 80) (cm : BitVec 4) (d : BitVec 8) (bi : BitVec 1) :
    codecStepPure v sb cm d bi = stepCodecBits v sb cm d bi := by
  have hpack : packCodec (unpackCodec sb) = sb := packCodec_unpackCodec sb
  cases v
  · simp only [codecStepPure, stepCodecBits, stepCodec, packCodecResp, unpackCodec, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    exact congrArg (_ ++ ·) hpack.symm
  · have hcm : cm = 0x0#4 ∨ cm = 0x1#4 ∨ cm = 0x2#4 ∨ cm = 0x3#4 ∨
               cm = 0x4#4 ∨ cm = 0x5#4 ∨ cm = 0x6#4 ∨ cm = 0x7#4 ∨
               cm = 0x8#4 ∨ cm = 0x9#4 ∨ cm = 0xA#4 ∨ cm = 0xB#4 ∨
               cm = 0xC#4 ∨ cm = 0xD#4 ∨ cm = 0xE#4 ∨ cm = 0xF#4 := BitLemmas.bv4_cases cm
    rcases hcm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [codecStepPure, stepCodecBits, stepCodec, crcStepMode, nrziEncodeBit, nrziDecodeBit,
                   unpackCodec, packCodec, packCodecResp,
                   CodecCmd.RESET, CodecCmd.RESET_32, CodecCmd.POLY_LO, CodecCmd.POLY_HI,
                   CodecCmd.POLY_B2, CodecCmd.POLY_B3, CodecCmd.MODE, CodecCmd.FEED,
                   CodecCmd.NRZI_DEC, CodecCmd.STUFF_BIT, CodecCmd.CRC_RAW,
                   CodecCmd.CRC_B2, CodecCmd.CRC_B3]
       simp only [Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
                  Bool.true_or, Bool.or_true]
       try (first
         | rfl
         | exact congrArg (_ ++ ·) hpack.symm
         | (simp only [show (0x1#4 == 0x0#4) = false by decide,
                       show (0x2#4 == 0x0#4) = false by decide, show (0x2#4 == 0x1#4) = false by decide,
                       show (0x3#4 == 0x0#4) = false by decide, show (0x3#4 == 0x1#4) = false by decide, show (0x3#4 == 0x2#4) = false by decide,
                       show (0x4#4 == 0x0#4) = false by decide, show (0x4#4 == 0x1#4) = false by decide, show (0x4#4 == 0x2#4) = false by decide, show (0x4#4 == 0x3#4) = false by decide,
                       show (0x5#4 == 0x0#4) = false by decide, show (0x5#4 == 0x1#4) = false by decide, show (0x5#4 == 0x2#4) = false by decide, show (0x5#4 == 0x3#4) = false by decide, show (0x5#4 == 0x4#4) = false by decide,
                       show (0x6#4 == 0x0#4) = false by decide, show (0x6#4 == 0x1#4) = false by decide, show (0x6#4 == 0x2#4) = false by decide, show (0x6#4 == 0x3#4) = false by decide, show (0x6#4 == 0x4#4) = false by decide,
                       show (0x7#4 == 0x0#4) = false by decide, show (0x7#4 == 0x1#4) = false by decide, show (0x7#4 == 0x2#4) = false by decide, show (0x7#4 == 0x3#4) = false by decide, show (0x7#4 == 0x4#4) = false by decide,
                       show (0x8#4 == 0x0#4) = false by decide, show (0x8#4 == 0x1#4) = false by decide, show (0x8#4 == 0x2#4) = false by decide, show (0x8#4 == 0x3#4) = false by decide, show (0x8#4 == 0x4#4) = false by decide, show (0x8#4 == 0x7#4) = false by decide,
                       show (0x9#4 == 0x0#4) = false by decide, show (0x9#4 == 0x1#4) = false by decide, show (0x9#4 == 0x2#4) = false by decide, show (0x9#4 == 0x3#4) = false by decide, show (0x9#4 == 0x4#4) = false by decide, show (0x9#4 == 0x7#4) = false by decide, show (0x9#4 == 0x8#4) = false by decide,
                       show (0xA#4 == 0x0#4) = false by decide, show (0xA#4 == 0x1#4) = false by decide, show (0xA#4 == 0x2#4) = false by decide, show (0xA#4 == 0x3#4) = false by decide, show (0xA#4 == 0x4#4) = false by decide, show (0xA#4 == 0x7#4) = false by decide, show (0xA#4 == 0x8#4) = false by decide, show (0xA#4 == 0x9#4) = false by decide,
                       show (0xB#4 == 0x0#4) = false by decide, show (0xB#4 == 0x1#4) = false by decide, show (0xB#4 == 0x2#4) = false by decide, show (0xB#4 == 0x3#4) = false by decide, show (0xB#4 == 0x4#4) = false by decide, show (0xB#4 == 0x7#4) = false by decide, show (0xB#4 == 0x8#4) = false by decide, show (0xB#4 == 0x9#4) = false by decide, show (0xB#4 == 0xA#4) = false by decide,
                       show (0xC#4 == 0x0#4) = false by decide, show (0xC#4 == 0x1#4) = false by decide, show (0xC#4 == 0x2#4) = false by decide, show (0xC#4 == 0x3#4) = false by decide, show (0xC#4 == 0x4#4) = false by decide, show (0xC#4 == 0x7#4) = false by decide, show (0xC#4 == 0x8#4) = false by decide, show (0xC#4 == 0x9#4) = false by decide, show (0xC#4 == 0xA#4) = false by decide, show (0xC#4 == 0xB#4) = false by decide,
                       show (0xD#4 == 0x0#4) = false by decide, show (0xD#4 == 0x1#4) = false by decide, show (0xD#4 == 0x2#4) = false by decide, show (0xD#4 == 0x3#4) = false by decide, show (0xD#4 == 0x4#4) = false by decide, show (0xD#4 == 0x7#4) = false by decide, show (0xD#4 == 0x8#4) = false by decide, show (0xD#4 == 0x9#4) = false by decide, show (0xD#4 == 0xA#4) = false by decide, show (0xD#4 == 0xB#4) = false by decide, show (0xD#4 == 0xC#4) = false by decide,
                       show (0xE#4 == 0x0#4) = false by decide, show (0xE#4 == 0x1#4) = false by decide, show (0xE#4 == 0x2#4) = false by decide, show (0xE#4 == 0x3#4) = false by decide, show (0xE#4 == 0x4#4) = false by decide, show (0xE#4 == 0x7#4) = false by decide, show (0xE#4 == 0x8#4) = false by decide, show (0xE#4 == 0x9#4) = false by decide, show (0xE#4 == 0xA#4) = false by decide, show (0xE#4 == 0xB#4) = false by decide, show (0xE#4 == 0xC#4) = false by decide, show (0xE#4 == 0xD#4) = false by decide,
                       show (0xF#4 == 0x0#4) = false by decide, show (0xF#4 == 0x1#4) = false by decide, show (0xF#4 == 0x2#4) = false by decide, show (0xF#4 == 0x3#4) = false by decide, show (0xF#4 == 0x4#4) = false by decide, show (0xF#4 == 0x7#4) = false by decide, show (0xF#4 == 0x8#4) = false by decide, show (0xF#4 == 0x9#4) = false by decide, show (0xF#4 == 0xA#4) = false by decide, show (0xF#4 == 0xB#4) = false by decide, show (0xF#4 == 0xC#4) = false by decide, show (0xF#4 == 0xD#4) = false by decide, show (0xF#4 == 0xE#4) = false by decide,
                       show (0x1#4 == 0xE#4) = false by decide, show (0x2#4 == 0xE#4) = false by decide, show (0x3#4 == 0xE#4) = false by decide, show (0x4#4 == 0xE#4) = false by decide,
                       show (0x5#4 == 0xE#4) = false by decide, show (0x6#4 == 0xE#4) = false by decide, show (0x7#4 == 0xE#4) = false by decide, show (0x8#4 == 0xE#4) = false by decide,
                       show (0x9#4 == 0xE#4) = false by decide, show (0xA#4 == 0xE#4) = false by decide, show (0xB#4 == 0xE#4) = false by decide, show (0xC#4 == 0xE#4) = false by decide,
                       show (0xD#4 == 0xE#4) = false by decide,
                       show (0x5#4 == 0xA#4) = false by decide, show (0x5#4 == 0xB#4) = false by decide, show (0x5#4 == 0xC#4) = false by decide, show (0x5#4 == 0xD#4) = false by decide,
                       show (0x6#4 == 0xA#4) = false by decide, show (0x6#4 == 0xB#4) = false by decide, show (0x6#4 == 0xC#4) = false by decide, show (0x6#4 == 0xD#4) = false by decide,
                       show (0x7#4 == 0xA#4) = false by decide, show (0x7#4 == 0xB#4) = false by decide, show (0x7#4 == 0xC#4) = false by decide, show (0x7#4 == 0xD#4) = false by decide,
                       show (0x8#4 == 0xA#4) = false by decide, show (0x8#4 == 0xB#4) = false by decide, show (0x8#4 == 0xC#4) = false by decide, show (0x8#4 == 0xD#4) = false by decide,
                       show (0x9#4 == 0xA#4) = false by decide, show (0x9#4 == 0xB#4) = false by decide, show (0x9#4 == 0xC#4) = false by decide, show (0x9#4 == 0xD#4) = false by decide,
                       show (0x3#4 == 0xA#4) = false by decide, show (0x3#4 == 0xB#4) = false by decide,
                       show (0x4#4 == 0xA#4) = false by decide, show (0x4#4 == 0xB#4) = false by decide,
                       Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.or_true, Bool.false_or]
            try (first | rfl | exact congrArg (_ ++ ·) hpack.symm))))

/--
**Master LambdaHDL Combinational Refinement Theorem (`codecStepExpr_eq_spec`)**:
Proves `LambdaHDL`'s optimized `codecStepExpr.opt` (emitted directly to `PlumbCodecStep`)
equals `Plumb.Spec.stepCodecBits` for ALL environments, valid flags, 80-bit states, commands,
data bytes, and bit inputs!
-/
theorem codecStepExpr_eq_spec (env : HEnv)
    (valid     : HExpr .bit)
    (stateBits : HExpr (.bv 80))
    (cmd       : HExpr (.bv 4))
    (dataIn    : HExpr (.bv 8))
    (bitIn     : HExpr (.bv 1)) :
    (codecStepExpr valid stateBits cmd dataIn bitIn).opt.eval env =
      stepCodecBits (valid.eval env) (stateBits.eval env) (cmd.eval env)
        (dataIn.eval env) (bitIn.eval env) := by
  rw [LambdaHDL.Proofs.eval_opt]
  dsimp only [codecStepExpr, HExpr.priorityMux, List.foldr, HExpr.eval]
  exact codecStepPure_eq_spec (valid.eval env) (stateBits.eval env) (cmd.eval env)
    (dataIn.eval env) (bitIn.eval env)

private theorem modState_mk_regs (r : HEnv) (m : String → MemRuntime) (c : List (String × ModState)) :
    (ModState.mk r m c).regs = r := rfl

private theorem env_setBit_bits_self (e : HEnv) (n : String) (v : Bool) :
    (e.setBit n v).bits n = v := by simp [HEnv.setBit]

private theorem env_setBit_valid_softRst (e : HEnv) (v : Bool) :
    (e.setBit "valid" v).bits "soft_rst" = e.bits "soft_rst" := by simp [HEnv.setBit]

private theorem env_setBV_bits (e : HEnv) {w : Nat} (n k : String) (v : BitVec w) :
    (e.setBV n v).bits k = e.bits k := rfl

private theorem env_setBit_bvs (e : HEnv) (n : String) (v : Bool) (w : Nat) (k : String) :
    (e.setBit n v).bvs w k = e.bvs w k := rfl

private theorem env_setBV_bvs_self (e : HEnv) {w : Nat} (n : String) (v : BitVec w) :
    (e.setBV n v).bvs w n = v := by simp [HEnv.setBV]

private theorem env_setBV_bvs_ne (e : HEnv) {w w' : Nat} (n k : String) (v : BitVec w) (h : (k == n) = false) :
    (e.setBV n v).bvs w' k = e.bvs w' k := by
  simp only [HEnv.setBV]
  split
  · simp [h]
  · rfl

/-- Pure functional sequential trace of `PlumbCodec` over cycles `t = 0, 1, 2, ...`. -/
def codecTrace
    (softRst : Nat → Bool)
    (valid   : Nat → Bool)
    (cmd     : Nat → BitVec 4)
    (dataIn  : Nat → BitVec 8)
    (bitIn   : Nat → BitVec 1) : Nat → BitVec 80
  | 0 => initCodecBits
  | t + 1 =>
    if softRst t then initCodecBits
    else BitVec.extractLsb' 0 80
      (stepCodecBits (valid t) (codecTrace softRst valid cmd dataIn bitIn t)
        (cmd t) (dataIn t) (bitIn t))

/-- Step `plumbCodecMod` via `LambdaHDL.stepModule` for `t` cycles. -/
def runCodecMod
    (softRst : Nat → Bool)
    (valid   : Nat → Bool)
    (cmd     : Nat → BitVec 4)
    (dataIn  : Nat → BitVec 8)
    (bitIn   : Nat → BitVec 1) : Nat → ModState
  | 0 => initModState 1 (fun _ => none) plumbCodecMod
  | t + 1 =>
    let inEnv : HEnv :=
      HEnv.empty
        |>.setBit "soft_rst" (softRst t)
        |>.setBit "valid"    (valid t)
        |>.setBV  "cmd"      (cmd t)
        |>.setBV  "data_in"  (dataIn t)
        |>.setBV  "bit_in"   (bitIn t)
    (stepModule 1 (fun _ => none) plumbCodecMod
      (runCodecMod softRst valid cmd dataIn bitIn t) inEnv).1

/--
**Master LambdaHDL Sequential Induction Theorem (`plumbCodecMod_eq_spec`)**:
By mathematical induction on cycle `t : Nat`, stepping `plumbCodecMod` via `LambdaHDL.stepModule`
matches `codecTrace` at EVERY cycle `t ≥ 0` for ALL possible input streams!
-/
theorem plumbCodecMod_eq_spec
    (softRst : Nat → Bool)
    (valid   : Nat → Bool)
    (cmd     : Nat → BitVec 4)
    (dataIn  : Nat → BitVec 8)
    (bitIn   : Nat → BitVec 1) :
    ∀ t : Nat,
      (runCodecMod softRst valid cmd dataIn bitIn t).regs.bvs 80 "state" =
        codecTrace softRst valid cmd dataIn bitIn t := by
  intro t
  induction t with
  | zero =>
    rfl
  | succ t ih =>
    simp only [runCodecMod, stepModule, combPortCount, List.map_nil, List.sum_nil, Nat.add_zero, Nat.repeat, plumbCodecMod, stepRule, RegUpdate.apply, modState_mk_regs,
               codecTrace, List.foldl, HEnv.setVal, HEnv.lookup, HExpr.eval,
               env_setBV_bvs_self, env_setBV_bvs_ne,
               env_setBit_bits_self, env_setBit_valid_softRst, env_setBV_bits,
               show ("cmd" == "bit_in") = false by decide,
               show ("cmd" == "data_in") = false by decide,
               show ("data_in" == "bit_in") = false by decide,
               ↓reduceIte]
    have hstep := codecStepExpr_eq_spec
      (((((((runCodecMod softRst valid cmd dataIn bitIn t).regs.setBit "soft_rst" (softRst t)).setBit
          "valid" (valid t)).setBV "cmd" (cmd t)).setBV "data_in" (dataIn t)).setBV
          "bit_in" (bitIn t)).setBV "stepped"
          (codecStepExpr (HExpr.bitRef "valid") (HExpr.bvRef 80 "state") (HExpr.bvRef 4 "cmd")
            (HExpr.bvRef 8 "data_in") (HExpr.bvRef 1 "bit_in") |>.eval
            ((((((runCodecMod softRst valid cmd dataIn bitIn t).regs.setBit "soft_rst" (softRst t)).setBit
              "valid" (valid t)).setBV "cmd" (cmd t)).setBV "data_in" (dataIn t)).setBV "bit_in" (bitIn t))))
      (HExpr.bitRef "valid") (HExpr.bvRef 80 "state") (HExpr.bvRef 4 "cmd")
      (HExpr.bvRef 8 "data_in") (HExpr.bvRef 1 "bit_in")
    rw [LambdaHDL.Proofs.eval_opt] at hstep
    rw [hstep]
    simp only [HExpr.eval, HEnv.lookup, env_setBV_bvs_self, env_setBV_bvs_ne, env_setBit_bvs,
               env_setBit_bits_self, env_setBV_bits,
               show ("state" == "stepped") = false by decide,
               show ("state" == "bit_in") = false by decide,
               show ("state" == "data_in") = false by decide,
               show ("state" == "cmd") = false by decide,
               show ("cmd" == "stepped") = false by decide,
               show ("cmd" == "bit_in") = false by decide,
               show ("cmd" == "data_in") = false by decide,
               show ("data_in" == "stepped") = false by decide,
               show ("data_in" == "bit_in") = false by decide,
               show ("bit_in" == "stepped") = false by decide,
               ih]

end Plumb.Proofs
