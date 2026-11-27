import Plumb.Spec.ISA

/-!
# Plumb Shared CRC / LFSR / Line-Codec Specification (`Plumb.Spec.Codec`)

Supports:
- Arbitrary polynomial reflected CRC/LFSR up to **32 bits**:
  - USB 1.1 CRC5: `poly = 0x0014`, `init = 0x001F` (complemented output, residue `0x06`)
  - USB 1.1 CRC16: `poly = 0xA001`, `init = 0xFFFF` (complemented output, residue `0xB001`)
  - IEEE 802.3 Ethernet 10BASE-T CRC-32: `poly = 0xEDB88320`, `init = 0xFFFFFFFF` (`RESET_32`, residue `0xDEBB20E3`)
- NRZI encode (`0` toggles line, `1` holds line) and NRZI decode (`cur == prev ? 1 : 0`)
- USB bit-stuffing detector (asserts `stuffReq` after 6 consecutive `1` bits; `STUFF_BIT` inserts stuffed `0` into NRZI without touching CRC)
- IEEE 802.3 Manchester line coding (`mode = 0x8`: 2× `FEED` emits `(~~~b, b)` and steps CRC exactly once per bit!)
-/

namespace Plumb.Spec

/-- 80-bit architectural state of the shared codec engine. -/
structure CodecState where
  crc       : BitVec 32 := 0x0000001F#32
  poly      : BitVec 32 := 0x00000014#32
  mode      : BitVec 4  := 0#4       -- b0: 1=CRC16/0=CRC5, b1: NRZI en, b2: stuff en, b3: Manchester
  nrziState : BitVec 1  := 1#1       -- USB J idle = 1 / Manchester phase (1=first half-bit, 0=second half-bit)
  onesCnt   : BitVec 3  := 0#3       -- consecutive 1s (0..6)
  lastOut   : BitVec 1  := 1#1
  stuffReq  : BitVec 1  := 0#1
  rxNrzi    : BitVec 1  := 1#1
  crc32En   : BitVec 1  := 0#1       -- 1=32-bit CRC mode (IEEE 802.3), 0=16/5-bit mode (USB)
  pad       : BitVec 4  := 0#4
  deriving Repr, BEq, DecidableEq

/-- Pack `CodecState` into canonical 80-bit vector. -/
def packCodec (c : CodecState) : BitVec 80 :=
  c.pad ++ c.crc32En ++ c.rxNrzi ++ c.stuffReq ++ c.lastOut ++ c.onesCnt ++ c.nrziState ++ c.mode ++ c.poly ++ c.crc

/-- Unpack 80-bit vector into `CodecState`. -/
def unpackCodec (v : BitVec 80) : CodecState :=
  { crc       := BitVec.extractLsb' 0  32 v
  , poly      := BitVec.extractLsb' 32 32 v
  , mode      := BitVec.extractLsb' 64 4  v
  , nrziState := BitVec.extractLsb' 68 1  v
  , onesCnt   := BitVec.extractLsb' 69 3  v
  , lastOut   := BitVec.extractLsb' 72 1  v
  , stuffReq  := BitVec.extractLsb' 73 1  v
  , rxNrzi    := BitVec.extractLsb' 74 1  v
  , crc32En   := BitVec.extractLsb' 75 1  v
  , pad       := BitVec.extractLsb' 76 4  v
  }

/-- Single reflected 16-bit CRC/LFSR bit step (for USB CRC5/CRC16 proofs). -/
def crcStep1 (crc poly : BitVec 16) (bit : BitVec 1) : BitVec 16 :=
  let fb := bit ^^^ BitVec.extractLsb' 0 1 crc
  let shifted := 0#1 ++ BitVec.extractLsb' 1 15 crc
  if fb == 1#1 then shifted ^^^ poly else shifted

/-- Single reflected 32-bit CRC bit step (for IEEE 802.3 Ethernet CRC-32 proofs). -/
def crcStep32 (crc poly : BitVec 32) (bit : BitVec 1) : BitVec 32 :=
  let fb := bit ^^^ BitVec.extractLsb' 0 1 crc
  let shifted := 0#1 ++ BitVec.extractLsb' 1 31 crc
  if fb == 1#1 then shifted ^^^ poly else shifted

/-- Unified 16-bit / 32-bit reflected CRC step controlled by `crc32En`. -/
def crcStepMode (crc poly : BitVec 32) (bit : BitVec 1) (crc32En : BitVec 1) : BitVec 32 :=
  let fb := bit ^^^ BitVec.extractLsb' 0 1 crc
  let shifted := if crc32En == 1#1 then (0#1 ++ BitVec.extractLsb' 1 31 crc)
                 else (0#17 ++ BitVec.extractLsb' 1 15 crc)
  let effPoly := if crc32En == 1#1 then poly else (0#16 ++ BitVec.extractLsb' 0 16 poly)
  if fb == 1#1 then shifted ^^^ effPoly else shifted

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
  let upperResp : CodecResp :=
    { outBit   := c.lastOut
    , stuffReq := c.stuffReq
    , crcLo    := BitVec.extractLsb' 16 8 c.crc
    , crcHi    := BitVec.extractLsb' 24 8 c.crc
    }
  if !valid then
    (c, defaultResp)
  else if cmd == CodecCmd.RESET then
    let is16 := BitVec.extractLsb' 0 1 c.mode
    let initCrc := if is16 == 1#1 then 0x0000FFFF#32 else 0x0000001F#32
    let c' := { c with
      crc := initCrc
      nrziState := 1#1
      onesCnt := 0#3
      lastOut := 1#1
      stuffReq := 0#1
      rxNrzi := 1#1
      crc32En := 0#1
    }
    (c', { defaultResp with outBit := 1#1, stuffReq := 0#1 })
  else if cmd == CodecCmd.RESET_32 then
    let c' := { c with
      crc := 0xFFFFFFFF#32
      poly := 0xEDB88320#32
      nrziState := 1#1
      onesCnt := 0#3
      lastOut := 1#1
      stuffReq := 0#1
      rxNrzi := 1#1
      crc32En := 1#1
    }
    (c', { defaultResp with outBit := 1#1, stuffReq := 0#1 })
  else if cmd == CodecCmd.POLY_LO then
    let p' := (BitVec.extractLsb' 8 24 c.poly) ++ dataIn
    ({ c with poly := p' }, defaultResp)
  else if cmd == CodecCmd.POLY_HI then
    let p' := (BitVec.extractLsb' 16 16 c.poly) ++ dataIn ++ (BitVec.extractLsb' 0 8 c.poly)
    ({ c with poly := p' }, defaultResp)
  else if cmd == CodecCmd.POLY_B2 then
    let p' := (BitVec.extractLsb' 24 8 c.poly) ++ dataIn ++ (BitVec.extractLsb' 0 16 c.poly)
    ({ c with poly := p' }, defaultResp)
  else if cmd == CodecCmd.POLY_B3 then
    let p' := dataIn ++ (BitVec.extractLsb' 0 24 c.poly)
    ({ c with poly := p' }, defaultResp)
  else if cmd == CodecCmd.MODE then
    ({ c with mode := BitVec.extractLsb' 0 4 dataIn }, defaultResp)
  else if cmd == CodecCmd.FEED then
    let nrziEn  := BitVec.extractLsb' 1 1 c.mode
    let stuffEn := BitVec.extractLsb' 2 1 c.mode
    let manchEn := BitVec.extractLsb' 3 1 c.mode
    let steppedCrc := crcStepMode c.crc c.poly bitIn c.crc32En
    -- In Manchester mode (non-NRZI), step CRC only on the first half-bit (nrziState == 1)
    -- so two FEED calls emit exact IEEE 802.3 (~~~b, b) while stepping CRC once per bit!
    let skipCrc := (nrziEn == 0#1) && (manchEn == 1#1) && (c.nrziState == 0#1)
    let nextCrc := if skipCrc then c.crc else steppedCrc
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
    let nextCrc := crcStepMode c.crc c.poly bitIn c.crc32En
    let outB := BitVec.extractLsb' 0 1 nextCrc
    let c' := { c with crc := nextCrc, lastOut := outB }
    (c', { outBit := outB, stuffReq := c.stuffReq, crcLo := BitVec.extractLsb' 0 8 nextCrc, crcHi := BitVec.extractLsb' 8 8 nextCrc })
  else if (cmd == CodecCmd.CRC_B2) || (cmd == CodecCmd.CRC_B3) then
    (c, upperResp)
  else
    -- CRC_LO / CRC_HI: pure read, state unchanged
    (c, defaultResp)

/-- Bit-packed codec step returning `(nextState80, resp18)` packed as `BitVec 98`. -/
def stepCodecBits
    (valid : Bool)
    (stateBits : BitVec 80)
    (cmd : BitVec 4)
    (dataIn : BitVec 8)
    (bitIn : BitVec 1) : BitVec 98 :=
  let (c', resp) := stepCodec valid (unpackCodec stateBits) cmd dataIn bitIn
  packCodecResp resp ++ packCodec c'

end Plumb.Spec
