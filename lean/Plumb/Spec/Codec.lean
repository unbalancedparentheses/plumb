import Plumb.Spec.ISA

/-!
# Plumb Shared CRC / LFSR / Line-Codec Specification (`Plumb.Spec.Codec`)

Supports:
- Arbitrary polynomial reflected CRC/LFSR up to 16 bits
  - USB 1.1 CRC5: `poly = 0x0014`, `init = 0x001F` (complemented output, residue `0x06` reflected / `0x0C` MSB)
  - USB 1.1 CRC16: `poly = 0xA001`, `init = 0xFFFF` (complemented output, residue `0xB001` reflected / `0x800D` MSB)
- NRZI encode (`0` toggles line, `1` holds line) and NRZI decode (`cur == prev ? 1 : 0`)
- USB bit-stuffing detector (asserts `stuffReq` after 6 consecutive `1` bits; `STUFF_BIT` inserts stuffed `0` into NRZI without touching CRC)
- Manchester toggle mode
-/

namespace Plumb.Spec

/-- 48-bit architectural state of the shared codec engine. -/
structure CodecState where
  crc       : BitVec 16 := 0x001F#16
  poly      : BitVec 16 := 0x0014#16
  mode      : BitVec 4  := 0#4       -- b0: 1=CRC16/0=CRC5, b1: NRZI en, b2: stuff en, b3: Manchester
  nrziState : BitVec 1  := 1#1       -- USB J idle = 1
  onesCnt   : BitVec 3  := 0#3       -- consecutive 1s (0..6)
  lastOut   : BitVec 1  := 1#1
  stuffReq  : BitVec 1  := 0#1
  rxNrzi    : BitVec 1  := 1#1
  pad       : BitVec 5  := 0#5
  deriving Repr, BEq, DecidableEq

/-- Pack `CodecState` into canonical 48-bit vector. -/
def packCodec (c : CodecState) : BitVec 48 :=
  c.pad ++ c.rxNrzi ++ c.stuffReq ++ c.lastOut ++ c.onesCnt ++ c.nrziState ++ c.mode ++ c.poly ++ c.crc

/-- Unpack 48-bit vector into `CodecState`. -/
def unpackCodec (v : BitVec 48) : CodecState :=
  { crc       := BitVec.extractLsb' 0  16 v
  , poly      := BitVec.extractLsb' 16 16 v
  , mode      := BitVec.extractLsb' 32 4  v
  , nrziState := BitVec.extractLsb' 36 1  v
  , onesCnt   := BitVec.extractLsb' 37 3  v
  , lastOut   := BitVec.extractLsb' 40 1  v
  , stuffReq  := BitVec.extractLsb' 41 1  v
  , rxNrzi    := BitVec.extractLsb' 42 1  v
  , pad       := BitVec.extractLsb' 43 5  v
  }

/-- Single reflected CRC/LFSR bit step: `fb = bit ^ crc[0]; next = (crc >> 1) ^ (fb ? poly : 0)`. -/
def crcStep1 (crc poly : BitVec 16) (bit : BitVec 1) : BitVec 16 :=
  let fb := bit ^^^ BitVec.extractLsb' 0 1 crc
  let shifted := 0#1 ++ BitVec.extractLsb' 1 15 crc
  if fb == 1#1 then shifted ^^^ poly else shifted

/-- Single NRZI encode step: `0` toggles `prev`, `1` holds `prev`. -/
def nrziEncodeBit (prev bit : BitVec 1) : BitVec 1 :=
  if bit == 1#1 then prev else ~~~prev

/-- Single NRZI decode step: `cur == prev` decodes as `1`, transition decodes as `0`. -/
def nrziDecodeBit (prev cur : BitVec 1) : BitVec 1 :=
  if cur == prev then 1#1 else 0#1

/--
Pure combinational step of the shared codec engine.
Returns `(nextState, response)`.
-/
def stepCodec
    (valid : Bool)
    (c : CodecState)
    (cmd : BitVec 4)
    (dataIn : BitVec 8)
    (bitIn : BitVec 1) : CodecState × CodecResp :=
  let defaultResp : CodecResp :=
    { outBit   := c.lastOut
    , stuffReq := c.stuffReq
    , crcLo    := BitVec.extractLsb' 0 8 c.crc
    , crcHi    := BitVec.extractLsb' 8 8 c.crc
    }
  if !valid then
    (c, defaultResp)
  else if cmd == CodecCmd.RESET then
    let is16 := BitVec.extractLsb' 0 1 c.mode
    let initCrc := if is16 == 1#1 then 0xFFFF#16 else 0x001F#16
    let c' := { c with
      crc := initCrc
      nrziState := 1#1
      onesCnt := 0#3
      lastOut := 1#1
      stuffReq := 0#1
      rxNrzi := 1#1
    }
    (c', { defaultResp with outBit := 1#1, stuffReq := 0#1 })
  else if cmd == CodecCmd.POLY_LO then
    let p' := (BitVec.extractLsb' 8 8 c.poly) ++ dataIn
    ({ c with poly := p' }, defaultResp)
  else if cmd == CodecCmd.POLY_HI then
    let p' := dataIn ++ (BitVec.extractLsb' 0 8 c.poly)
    ({ c with poly := p' }, defaultResp)
  else if cmd == CodecCmd.MODE then
    ({ c with mode := BitVec.extractLsb' 0 4 dataIn }, defaultResp)
  else if cmd == CodecCmd.FEED then
    let nextCrc := crcStep1 c.crc c.poly bitIn
    let nrziEn  := BitVec.extractLsb' 1 1 c.mode
    let stuffEn := BitVec.extractLsb' 2 1 c.mode
    let manchEn := BitVec.extractLsb' 3 1 c.mode
    let nextNrzi := nrziEncodeBit c.nrziState bitIn
    let outBit :=
      if nrziEn == 1#1 then nextNrzi
      else if manchEn == 1#1 then bitIn ^^^ c.nrziState
      else bitIn
    let nextOnes :=
      if bitIn == 1#1 then
        if c.onesCnt == 6#3 then 6#3 else c.onesCnt + 1#3
      else
        0#3
    let req : BitVec 1 :=
      if (stuffEn == 1#1) && (nextOnes == 6#3) then 1#1 else 0#1
    let c' := { c with
      crc       := nextCrc
      nrziState := if nrziEn == 1#1 then nextNrzi else ~~~c.nrziState
      onesCnt   := nextOnes
      lastOut   := outBit
      stuffReq  := req
    }
    (c', { outBit := outBit, stuffReq := req, crcLo := BitVec.extractLsb' 0 8 nextCrc, crcHi := BitVec.extractLsb' 8 8 nextCrc })
  else if cmd == CodecCmd.NRZI_DEC then
    let dec := nrziDecodeBit c.rxNrzi bitIn
    let c' := { c with rxNrzi := bitIn, lastOut := dec }
    (c', { defaultResp with outBit := dec })
  else if cmd == CodecCmd.STUFF_BIT then
    let nextNrzi := ~~~c.nrziState
    let c' := { c with nrziState := nextNrzi, onesCnt := 0#3, lastOut := nextNrzi, stuffReq := 0#1 }
    (c', { defaultResp with outBit := nextNrzi, stuffReq := 0#1 })
  else if cmd == CodecCmd.CRC_RAW then
    let nextCrc := crcStep1 c.crc c.poly bitIn
    let outB := BitVec.extractLsb' 0 1 nextCrc
    let c' := { c with crc := nextCrc, lastOut := outB }
    (c', { outBit := outB, stuffReq := c.stuffReq, crcLo := BitVec.extractLsb' 0 8 nextCrc, crcHi := BitVec.extractLsb' 8 8 nextCrc })
  else
    -- CRC_LO / CRC_HI: pure read, state unchanged
    (c, defaultResp)

/-- Bit-packed codec step returning `(nextState48, resp18)` packed as `BitVec 66`. -/
def stepCodecBits
    (valid : Bool)
    (stateBits : BitVec 48)
    (cmd : BitVec 4)
    (dataIn : BitVec 8)
    (bitIn : BitVec 1) : BitVec 66 :=
  let (c', resp) := stepCodec valid (unpackCodec stateBits) cmd dataIn bitIn
  packCodecResp resp ++ packCodec c'

end Plumb.Spec
