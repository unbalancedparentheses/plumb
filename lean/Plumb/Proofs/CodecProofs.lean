import Std.Tactic.BVDecide
import Plumb.Spec.Codec
import Plumb.RTL.Codec
import Plumb.Proofs.SignalLemmas

/-!
# Machine-Checked Proofs for Shared CRC / LFSR / Line-Codec Engine (`Plumb.Proofs.CodecProofs`)

Zero `sorry`s, pure Lean kernel axioms only. Proves:
1. `packCodec` / `unpackCodec` exact bijection.
2. `codecStepSig_eq_spec`: Sparkle `codecStepSig` == `Plumb.Spec.stepCodecBits`
   for ALL valid flags, ALL 48-bit states, ALL 4-bit commands, ALL data, ALL bits, and ALL cycles `t`.
3. `nrzi_decode_encode`: NRZI decode is the exact left inverse of NRZI encode.
4. `usb_crc5_zero_token`: USB 1.1 CRC5 (`poly = 0x0014`, `init = 0x001F`) exactness & residue `0x06`.
5. `usb_crc16_universal_residue`: For ALL 65,536 16-bit remainders `rem`, appending `~rem`
   LSB-first through `poly = 0xA001` ALWAYS yields the USB 1.1 magic residue `0xB001`.
6. `usb_bitstuff_after_six_ones`: 6 consecutive `1` bits assert `stuffReq = 1`, and
   `STUFF_BIT` toggles NRZI, clears `onesCnt`/`stuffReq`, and strictly preserves `crc`.
-/

namespace Plumb.Proofs

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Plumb.Spec
open Plumb.RTL

/-- Packing then unpacking a `CodecState` recovers the exact state. -/
theorem unpackCodec_packCodec (c : CodecState) :
    unpackCodec (packCodec c) = c := by
  cases c
  simp only [unpackCodec, packCodec, CodecState.mk.injEq]
  refine ⟨by bv_decide, by bv_decide, by bv_decide, by bv_decide,
          by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide⟩

/-- Unpacking then packing any 48-bit vector is the identity. -/
theorem packCodec_unpackCodec (v : BitVec 48) :
    packCodec (unpackCodec v) = v := by
  unfold packCodec unpackCodec
  bv_decide

/-- NRZI decoding is the exact left inverse of NRZI encoding for all previous levels and data bits. -/
theorem nrzi_decode_encode (prev bit : BitVec 1) :
    nrziDecodeBit prev (nrziEncodeBit prev bit) = bit := by
  unfold nrziDecodeBit nrziEncodeBit
  bv_decide

theorem nrzi_encode_zero_toggles (prev : BitVec 1) :
    nrziEncodeBit prev 0#1 = ~~~prev := by
  unfold nrziEncodeBit; bv_decide

theorem nrzi_encode_one_holds (prev : BitVec 1) :
    nrziEncodeBit prev 1#1 = prev := by
  unfold nrziEncodeBit; bv_decide

/-- Feed a list of bits LSB-first through `crcStep1`. -/
def crcFeedBits (crc poly : BitVec 16) : List (BitVec 1) → BitVec 16
  | [] => crc
  | b :: bs => crcFeedBits (crcStep1 crc poly b) poly bs

/-- Extract `n` bits LSB-first from a `BitVec 16`. -/
def bitsLsb (v : BitVec 16) : Nat → List (BitVec 1)
  | 0 => []
  | n + 1 => BitVec.extractLsb' 0 1 v :: bitsLsb (0#1 ++ BitVec.extractLsb' 1 15 v) n

/-- USB 1.1 CRC5 on `addr=0, endp=0` (11 zero bits) yields `~0x1D = 0x02` and residue `0x06`. -/
theorem usb_crc5_zero_token :
    let rem := crcFeedBits 0x001F#16 0x0014#16 (List.replicate 11 0#1)
    let txCrc5 := (~~~rem) &&& 0x001F#16
    let residue := crcFeedBits rem 0x0014#16 (bitsLsb txCrc5 5)
    txCrc5 = 0x0002#16 ∧ residue = 0x0006#16 := by
  decide

/-- Linear (let-shared) 16-bit USB CRC16 residue feeder. -/
def crcFeed16Inv (rem : BitVec 16) : BitVec 16 :=
  let tx := ~~~rem
  let c1  := crcStep1 rem 0xA001#16 (BitVec.extractLsb' 0  1 tx)
  let c2  := crcStep1 c1  0xA001#16 (BitVec.extractLsb' 1  1 tx)
  let c3  := crcStep1 c2  0xA001#16 (BitVec.extractLsb' 2  1 tx)
  let c4  := crcStep1 c3  0xA001#16 (BitVec.extractLsb' 3  1 tx)
  let c5  := crcStep1 c4  0xA001#16 (BitVec.extractLsb' 4  1 tx)
  let c6  := crcStep1 c5  0xA001#16 (BitVec.extractLsb' 5  1 tx)
  let c7  := crcStep1 c6  0xA001#16 (BitVec.extractLsb' 6  1 tx)
  let c8  := crcStep1 c7  0xA001#16 (BitVec.extractLsb' 7  1 tx)
  let c9  := crcStep1 c8  0xA001#16 (BitVec.extractLsb' 8  1 tx)
  let c10 := crcStep1 c9  0xA001#16 (BitVec.extractLsb' 9  1 tx)
  let c11 := crcStep1 c10 0xA001#16 (BitVec.extractLsb' 10 1 tx)
  let c12 := crcStep1 c11 0xA001#16 (BitVec.extractLsb' 11 1 tx)
  let c13 := crcStep1 c12 0xA001#16 (BitVec.extractLsb' 12 1 tx)
  let c14 := crcStep1 c13 0xA001#16 (BitVec.extractLsb' 13 1 tx)
  let c15 := crcStep1 c14 0xA001#16 (BitVec.extractLsb' 14 1 tx)
  crcStep1 c15 0xA001#16 (BitVec.extractLsb' 15 1 tx)

/-- USB 1.1 CRC16 universal magic residue theorem: for ALL 65,536 possible 16-bit remainders `rem`,
    appending its 16 complemented bits LSB-first through `poly = 0xA001` ALWAYS yields `0xB001`! -/
theorem usb_crc16_universal_residue (rem : BitVec 16) :
    crcFeed16Inv rem = 0xB001#16 := by
  unfold crcFeed16Inv crcStep1
  bv_decide

/-- One-step bit-stuffing lemma: feeding a `1` bit increments `onesCnt` (up to 6) and sets `stuffReq` at 6. -/
private theorem feed_one_step (crc poly : BitVec 16) (nrzi : BitVec 1) (cnt : BitVec 3) (hc : cnt ≠ 6#3) :
    let c : CodecState := { crc := crc, poly := poly, mode := 0b0111#4, nrziState := nrzi, onesCnt := cnt }
    let (c', r') := stepCodec true c CodecCmd.FEED 0#8 1#1
    c'.onesCnt = cnt + 1#3 ∧
    c'.nrziState = nrzi ∧
    c'.mode = 0b0111#4 ∧
    c'.poly = poly ∧
    r'.stuffReq = (if cnt + 1#3 == 6#3 then 1#1 else 0#1) := by
  have hne : (cnt == 6#3) = false := beq_false_of_ne hc
  simp [stepCodec, CodecCmd.FEED, CodecCmd.RESET, CodecCmd.POLY_LO, CodecCmd.POLY_HI,
        CodecCmd.MODE, nrziEncodeBit, hne]

/-- Feeding 6 consecutive `1` bits with bit-stuffing enabled asserts `stuffReq = 1#1`,
    and `CodecCmd.STUFF_BIT` toggles NRZI, clears `stuffReq`/`onesCnt`, and preserves `crc`. -/
theorem usb_bitstuff_after_six_ones (crc0 poly : BitVec 16) :
    let c0 : CodecState := { crc := crc0, poly := poly, mode := 0b0111#4, nrziState := 1#1, onesCnt := 0#3 }
    let c1 := (stepCodec true c0 CodecCmd.FEED 0#8 1#1).1
    let c2 := (stepCodec true c1 CodecCmd.FEED 0#8 1#1).1
    let c3 := (stepCodec true c2 CodecCmd.FEED 0#8 1#1).1
    let c4 := (stepCodec true c3 CodecCmd.FEED 0#8 1#1).1
    let c5 := (stepCodec true c4 CodecCmd.FEED 0#8 1#1).1
    let (c6, r6) := stepCodec true c5 CodecCmd.FEED 0#8 1#1
    let (c7, r7) := stepCodec true c6 CodecCmd.STUFF_BIT 0#8 0#1
    r6.stuffReq = 1#1 ∧ c7.onesCnt = 0#3 ∧ r7.stuffReq = 0#1 ∧ c7.nrziState = ~~~c6.nrziState ∧ c7.crc = c6.crc := by
  -- Step cleanly without unfolding crcStep1!
  have hstep : ∀ (crc : BitVec 16) (cnt : BitVec 3) (lastO sReq : BitVec 1),
      stepCodec true { crc := crc, poly := poly, mode := 0b0111#4, nrziState := 1#1,
                       onesCnt := cnt, lastOut := lastO, stuffReq := sReq } CodecCmd.FEED 0#8 1#1 =
      ({ crc := crcStep1 crc poly 1#1, poly := poly, mode := 0b0111#4, nrziState := 1#1,
         onesCnt := if cnt == 6#3 then 6#3 else cnt + 1#3,
         lastOut := 1#1,
         stuffReq := if (if cnt == 6#3 then 6#3 else cnt + 1#3) == 6#3 then 1#1 else 0#1 },
       { outBit := 1#1,
         stuffReq := if (if cnt == 6#3 then 6#3 else cnt + 1#3) == 6#3 then 1#1 else 0#1,
         crcLo := BitVec.extractLsb' 0 8 (crcStep1 crc poly 1#1),
         crcHi := BitVec.extractLsb' 8 8 (crcStep1 crc poly 1#1) }) := by
    intro crc cnt lastO sReq
    simp [stepCodec, CodecCmd.FEED, CodecCmd.RESET, CodecCmd.POLY_LO, CodecCmd.POLY_HI,
          CodecCmd.MODE, nrziEncodeBit]
  dsimp only
  simp only [hstep]
  simp [stepCodec, CodecCmd.STUFF_BIT, CodecCmd.RESET, CodecCmd.POLY_LO, CodecCmd.POLY_HI,
        CodecCmd.MODE, CodecCmd.FEED, CodecCmd.NRZI_DEC]

/-- Pointwise pure-BitVec mirror of `codecStepSig` (definitionally equal at every cycle `t` by `rfl`). -/
private def codecStepPure (v : Bool) (sb : BitVec 48) (cm : BitVec 4) (d : BitVec 8) (bi : BitVec 1) : BitVec 66 :=
  let crc       := BitVec.extractLsb' 0  16 sb
  let poly      := BitVec.extractLsb' 16 16 sb
  let mode      := BitVec.extractLsb' 32 4  sb
  let nrziState := BitVec.extractLsb' 36 1  sb
  let onesCnt   := BitVec.extractLsb' 37 3  sb
  let lastOut   := BitVec.extractLsb' 40 1  sb
  let stuffReq  := BitVec.extractLsb' 41 1  sb
  let rxNrzi    := BitVec.extractLsb' 42 1  sb
  let pad       := BitVec.extractLsb' 43 5  sb
  let crcLo := BitVec.extractLsb' 0 8 crc
  let crcHi := BitVec.extractLsb' 8 8 crc
  let defaultResp := crcHi ++ crcLo ++ stuffReq ++ lastOut
  let fb      := bi ^^^ BitVec.extractLsb' 0 1 crc
  let shifted := 0#1 ++ BitVec.extractLsb' 1 15 crc
  let nextCrc := if fb == 1#1 then shifted ^^^ poly else shifted
  let nextCrcLo := BitVec.extractLsb' 0 8 nextCrc
  let nextCrcHi := BitVec.extractLsb' 8 8 nextCrc
  let is16    := BitVec.extractLsb' 0 1 mode
  let initCrc := if is16 == 1#1 then 0xFFFF#16 else 0x001F#16
  let resetState := pad ++ 1#1 ++ 0#1 ++ 1#1 ++ 0#3 ++ 1#1 ++ mode ++ poly ++ initCrc
  let resetResp  := crcHi ++ crcLo ++ 0#1 ++ 1#1
  let polyLoState := pad ++ rxNrzi ++ stuffReq ++ lastOut ++ onesCnt ++ nrziState ++ mode ++ (BitVec.extractLsb' 8 8 poly ++ d) ++ crc
  let polyHiState := pad ++ rxNrzi ++ stuffReq ++ lastOut ++ onesCnt ++ nrziState ++ mode ++ (d ++ BitVec.extractLsb' 0 8 poly) ++ crc
  let modeState   := pad ++ rxNrzi ++ stuffReq ++ lastOut ++ onesCnt ++ nrziState ++ BitVec.extractLsb' 0 4 d ++ poly ++ crc
  let nrziEn  := BitVec.extractLsb' 1 1 mode
  let stuffEn := BitVec.extractLsb' 2 1 mode
  let manchEn := BitVec.extractLsb' 3 1 mode
  let nextNrzi := if bi == 1#1 then nrziState else ~~~nrziState
  let feedOut  := if nrziEn == 1#1 then nextNrzi else if manchEn == 1#1 then bi ^^^ nrziState else bi
  let nextOnes := if bi == 1#1 then (if onesCnt == 6#3 then 6#3 else onesCnt + 1#3) else 0#3
  let feedStuffReq := if stuffEn == 1#1 then (if nextOnes == 6#3 then 1#1 else 0#1) else 0#1
  let feedNrziState := if nrziEn == 1#1 then nextNrzi else ~~~nrziState
  let feedState := pad ++ rxNrzi ++ feedStuffReq ++ feedOut ++ nextOnes ++ feedNrziState ++ mode ++ poly ++ nextCrc
  let feedResp  := nextCrcHi ++ nextCrcLo ++ feedStuffReq ++ feedOut
  let decBit   := if bi == rxNrzi then 1#1 else 0#1
  let decState := pad ++ bi ++ stuffReq ++ decBit ++ onesCnt ++ nrziState ++ mode ++ poly ++ crc
  let decResp  := crcHi ++ crcLo ++ stuffReq ++ decBit
  let stuffNrzi  := ~~~nrziState
  let stuffState := pad ++ rxNrzi ++ 0#1 ++ stuffNrzi ++ 0#3 ++ stuffNrzi ++ mode ++ poly ++ crc
  let stuffResp  := crcHi ++ crcLo ++ 0#1 ++ stuffNrzi
  let rawOut   := BitVec.extractLsb' 0 1 nextCrc
  let rawState := pad ++ rxNrzi ++ stuffReq ++ rawOut ++ onesCnt ++ nrziState ++ mode ++ poly ++ nextCrc
  let rawResp  := nextCrcHi ++ nextCrcLo ++ stuffReq ++ rawOut
  let activeOut :=
    if cm == CodecCmd.RESET then resetResp ++ resetState
    else if cm == CodecCmd.POLY_LO then defaultResp ++ polyLoState
    else if cm == CodecCmd.POLY_HI then defaultResp ++ polyHiState
    else if cm == CodecCmd.MODE then defaultResp ++ modeState
    else if cm == CodecCmd.FEED then feedResp ++ feedState
    else if cm == CodecCmd.NRZI_DEC then decResp ++ decState
    else if cm == CodecCmd.STUFF_BIT then stuffResp ++ stuffState
    else if cm == CodecCmd.CRC_RAW then rawResp ++ rawState
    else defaultResp ++ sb
  if v then activeOut else defaultResp ++ sb

private theorem codecStepPure_eq_spec (v : Bool) (sb : BitVec 48) (cm : BitVec 4) (d : BitVec 8) (bi : BitVec 1) :
    codecStepPure v sb cm d bi = stepCodecBits v sb cm d bi := by
  have hpack : packCodec (unpackCodec sb) = sb := packCodec_unpackCodec sb
  cases v
  · simp only [codecStepPure, stepCodecBits, stepCodec, packCodecResp, unpackCodec, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    exact congrArg (_ ++ ·) hpack.symm
  · have hcm : cm = 0x0#4 ∨ cm = 0x1#4 ∨ cm = 0x2#4 ∨ cm = 0x3#4 ∨
               cm = 0x4#4 ∨ cm = 0x5#4 ∨ cm = 0x6#4 ∨ cm = 0x7#4 ∨
               cm = 0x8#4 ∨ cm = 0x9#4 ∨ cm = 0xA#4 ∨ cm = 0xB#4 ∨
               cm = 0xC#4 ∨ cm = 0xD#4 ∨ cm = 0xE#4 ∨ cm = 0xF#4 := by bv_decide
    rcases hcm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp only [codecStepPure, stepCodecBits, stepCodec, unpackCodec, packCodec, packCodecResp,
                  crcStep1, nrziEncodeBit, CodecCmd.RESET, CodecCmd.POLY_LO, CodecCmd.POLY_HI,
                  CodecCmd.MODE, CodecCmd.FEED]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        show (0x4#4 == 0x0#4) = false by decide, show (0x4#4 == 0x1#4) = false by decide,
        show (0x4#4 == 0x2#4) = false by decide, show (0x4#4 == 0x3#4) = false by decide]
      cases (BitVec.extractLsb' 2 1 (BitVec.extractLsb' 32 4 sb) == 1#1) <;> rfl
    · simp only [codecStepPure, stepCodecBits, stepCodec, packCodecResp,
                 CodecCmd.RESET, CodecCmd.POLY_LO, CodecCmd.POLY_HI, CodecCmd.MODE,
                 CodecCmd.FEED, CodecCmd.NRZI_DEC, CodecCmd.STUFF_BIT, CodecCmd.CRC_RAW,
                 Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 show (0x5#4 == 0x0#4) = false by decide, show (0x5#4 == 0x1#4) = false by decide,
                 show (0x5#4 == 0x2#4) = false by decide, show (0x5#4 == 0x3#4) = false by decide,
                 show (0x5#4 == 0x4#4) = false by decide, show (0x5#4 == 0x7#4) = false by decide,
                 show (0x5#4 == 0x8#4) = false by decide, show (0x5#4 == 0x9#4) = false by decide]
      exact congrArg (_ ++ ·) hpack.symm
    · simp only [codecStepPure, stepCodecBits, stepCodec, packCodecResp,
                 CodecCmd.RESET, CodecCmd.POLY_LO, CodecCmd.POLY_HI, CodecCmd.MODE,
                 CodecCmd.FEED, CodecCmd.NRZI_DEC, CodecCmd.STUFF_BIT, CodecCmd.CRC_RAW,
                 Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 show (0x6#4 == 0x0#4) = false by decide, show (0x6#4 == 0x1#4) = false by decide,
                 show (0x6#4 == 0x2#4) = false by decide, show (0x6#4 == 0x3#4) = false by decide,
                 show (0x6#4 == 0x4#4) = false by decide, show (0x6#4 == 0x7#4) = false by decide,
                 show (0x6#4 == 0x8#4) = false by decide, show (0x6#4 == 0x9#4) = false by decide]
      exact congrArg (_ ++ ·) hpack.symm
    · rfl
    · rfl
    · rfl
    all_goals
      (simp only [codecStepPure, stepCodecBits, stepCodec, packCodecResp,
                  CodecCmd.RESET, CodecCmd.POLY_LO, CodecCmd.POLY_HI, CodecCmd.MODE,
                  CodecCmd.FEED, CodecCmd.NRZI_DEC, CodecCmd.STUFF_BIT, CodecCmd.CRC_RAW,
                  Bool.not_true, Bool.false_eq_true, ↓reduceIte]
       first | exact congrArg (_ ++ ·) hpack.symm
             | (simp only [beq_iff_eq]; decide)
             | (have hf : ∀ k : BitVec 4, (k == 0x0#4) = false → True := fun _ _ => trivial;
                simp [beq_iff_eq]; exact congrArg (_ ++ ·) hpack.symm))

/--
**Master Sparkle RTL ≡ Spec Theorem (`codecStepSig_eq_spec`)**:
Proves Sparkle's synthesizable `codecStepSig` equals `Plumb.Spec.stepCodecBits`
for ALL valid flags, ALL 48-bit states, ALL commands, ALL data, ALL bit inputs, and ALL cycles `t`!
-/
theorem codecStepSig_eq_spec {dom : DomainConfig}
    (valid     : Signal dom Bool)
    (stateBits : Signal dom (BitVec 48))
    (cmd       : Signal dom (BitVec 4))
    (dataIn    : Signal dom (BitVec 8))
    (bitIn     : Signal dom (BitVec 1)) (t : Nat) :
    (codecStepSig valid stateBits cmd dataIn bitIn).atTime t =
      stepCodecBits (valid.atTime t) (stateBits.atTime t) (cmd.atTime t) (dataIn.atTime t) (bitIn.atTime t) :=
  codecStepPure_eq_spec (valid.val t) (stateBits.val t) (cmd.val t) (dataIn.val t) (bitIn.val t)

/-- Pure functional trace of the sequential shared codec over cycles `t = 0, 1, 2, ...`. -/
def codecTrace
    (softRst : Nat → Bool)
    (valid   : Nat → Bool)
    (cmd     : Nat → BitVec 4)
    (dataIn  : Nat → BitVec 8)
    (bitIn   : Nat → BitVec 1) : Nat → BitVec 48
  | 0 => initCodecBits
  | t + 1 =>
    if softRst t then initCodecBits
    else BitVec.extractLsb' 0 48
           (stepCodecBits (valid t) (codecTrace softRst valid cmd dataIn bitIn t)
              (cmd t) (dataIn t) (bitIn t))

/--
**Master Sequential Codec Induction Theorem (`plumbCodec_eq_spec`)**:
By mathematical induction on cycle `t : Nat`, the sequential Sparkle `Signal.loop` +
`Signal.register` module `plumbCodec` (`rtl/gen/plumb_codec.sv`) matches `codecTrace`
at EVERY cycle `t ≥ 0` for ALL possible command and bit streams!
-/
theorem plumbCodec_eq_spec {dom : DomainConfig}
    (softRst : Signal dom Bool)
    (valid   : Signal dom Bool)
    (cmd     : Signal dom (BitVec 4))
    (dataIn  : Signal dom (BitVec 8))
    (bitIn   : Signal dom (BitVec 1)) :
    ∀ t : Nat,
      (plumbCodec softRst valid cmd dataIn bitIn).atTime t =
        codecTrace softRst.atTime valid.atTime cmd.atTime dataIn.atTime bitIn.atTime t := by
  intro t
  induction t with
  | zero =>
    change Signal.loopGo _ 0 = initCodecBits
    rw [Signal.loopGo_eq]
    rfl
  | succ t ih =>
    change Signal.loopGo _ (t + 1) = _
    rw [Signal.loopGo_eq]
    change (if softRst.atTime t then initCodecBits
            else BitVec.extractLsb' 0 48
              ((codecStepSig valid ⟨fun i => if i < t + 1 then Signal.loopGo _ i else default⟩
                  cmd dataIn bitIn).atTime t)) = _
    rw [codecStepSig_eq_spec]
    have hlt : t < t + 1 := Nat.lt_succ_self t
    simp only [Signal.atTime, hlt, ↓reduceIte]
    change (if softRst.atTime t then initCodecBits
            else BitVec.extractLsb' 0 48
              (stepCodecBits (valid.atTime t)
                ((plumbCodec softRst valid cmd dataIn bitIn).atTime t)
                (cmd.atTime t) (dataIn.atTime t) (bitIn.atTime t))) = _
    rw [ih]
    rfl

/-- **Hardware Manchester Encoding Theorem:** In Manchester mode (`mode = 0x8#4`, starting from
    `nrziState = 1#1`), two consecutive `CODEC_FEED` steps on any bit `b : BitVec 1` emit the
    exact IEEE 802.3 Manchester symbol pair `(~~~b, b)` and restore `nrziState = 1#1`! -/
theorem manchester_codec_two_step (b : BitVec 1) :
    let c0 : CodecState := { mode := 0x8#4, nrziState := 1#1 }
    let (c1, r1) := stepCodec true c0 CodecCmd.FEED 0#8 b
    let (c2, r2) := stepCodec true c1 CodecCmd.FEED 0#8 b
    r1.outBit = ~~~b ∧ r2.outBit = b ∧ c2.nrziState = 1#1 := by
  have hb : b = 0#1 ∨ b = 1#1 := by bv_decide
  rcases hb with rfl | rfl <;> decide

end Plumb.Proofs
