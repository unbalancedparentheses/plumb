import Sparkle
import Sparkle.Compiler.Elab
import Plumb.Spec.Codec

/-!
# Synthesizable Sparkle Shared CRC / LFSR / Line-Codec Engine (`Plumb.RTL.Codec`)
-/

namespace Plumb.RTL

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Plumb.Spec

/-- Canonical reset state of the shared codec (`packCodec {}`). -/
def initCodecBits : BitVec 48 := packCodec {}

/-- Synthesizable combinational step of the shared codec.
    Returns packed `BitVec 66`: `{resp18, nextState48}` where
    `resp18 = {crcHi[7:0], crcLo[7:0], stuffReq[0], outBit[0]}`. -/
def codecStepSig {dom : DomainConfig}
    (valid     : Signal dom Bool)
    (stateBits : Signal dom (BitVec 48))
    (cmd       : Signal dom (BitVec 4))
    (dataIn    : Signal dom (BitVec 8))
    (bitIn     : Signal dom (BitVec 1)) : Signal dom (BitVec 66) :=
  let crc       := stateBits.map (BitVec.extractLsb' 0  16 ·)
  let poly      := stateBits.map (BitVec.extractLsb' 16 16 ·)
  let mode      := stateBits.map (BitVec.extractLsb' 32 4  ·)
  let nrziState := stateBits.map (BitVec.extractLsb' 36 1  ·)
  let onesCnt   := stateBits.map (BitVec.extractLsb' 37 3  ·)
  let lastOut   := stateBits.map (BitVec.extractLsb' 40 1  ·)
  let stuffReq  := stateBits.map (BitVec.extractLsb' 41 1  ·)
  let rxNrzi    := stateBits.map (BitVec.extractLsb' 42 1  ·)
  let pad       := stateBits.map (BitVec.extractLsb' 43 5  ·)

  let crcLo := crc.map (BitVec.extractLsb' 0 8 ·)
  let crcHi := crc.map (BitVec.extractLsb' 8 8 ·)
  let defaultResp : Signal dom (BitVec 18) := crcHi ++ crcLo ++ stuffReq ++ lastOut

  -- CRC 1-bit reflected LFSR step
  let fb      := bitIn ^^^ (crc.map (BitVec.extractLsb' 0 1 ·))
  let shifted : Signal dom (BitVec 16) := (0#1 : BitVec 1) ++ (crc.map (BitVec.extractLsb' 1 15 ·))
  let nextCrc := Signal.mux (fb === (1#1 : BitVec 1)) (shifted ^^^ poly) shifted
  let nextCrcLo := nextCrc.map (BitVec.extractLsb' 0 8 ·)
  let nextCrcHi := nextCrc.map (BitVec.extractLsb' 8 8 ·)

  -- RESET values
  let is16    := mode.map (BitVec.extractLsb' 0 1 ·)
  let initCrc := Signal.mux (is16 === (1#1 : BitVec 1)) (Signal.lit dom 0xFFFF#16) (Signal.lit dom 0x001F#16)
  let resetState : Signal dom (BitVec 48) :=
    pad ++ (1#1 : BitVec 1) ++ (0#1 : BitVec 1) ++ (1#1 : BitVec 1) ++ (0#3 : BitVec 3) ++
    (1#1 : BitVec 1) ++ mode ++ poly ++ initCrc
  let resetResp : Signal dom (BitVec 18) :=
    crcHi ++ crcLo ++ (0#1 : BitVec 1) ++ (1#1 : BitVec 1)

  -- POLY_LO / POLY_HI / MODE
  let polyLoState : Signal dom (BitVec 48) :=
    pad ++ rxNrzi ++ stuffReq ++ lastOut ++ onesCnt ++ nrziState ++ mode ++
    ((poly.map (BitVec.extractLsb' 8 8 ·)) ++ dataIn) ++ crc
  let polyHiState : Signal dom (BitVec 48) :=
    pad ++ rxNrzi ++ stuffReq ++ lastOut ++ onesCnt ++ nrziState ++ mode ++
    (dataIn ++ (poly.map (BitVec.extractLsb' 0 8 ·))) ++ crc
  let modeState : Signal dom (BitVec 48) :=
    pad ++ rxNrzi ++ stuffReq ++ lastOut ++ onesCnt ++ nrziState ++
    (dataIn.map (BitVec.extractLsb' 0 4 ·)) ++ poly ++ crc

  -- FEED (CRC + NRZI/Manchester + Bit-stuffing)
  let nrziEn  := mode.map (BitVec.extractLsb' 1 1 ·)
  let stuffEn := mode.map (BitVec.extractLsb' 2 1 ·)
  let manchEn := mode.map (BitVec.extractLsb' 3 1 ·)
  let nextNrzi := Signal.mux (bitIn === (1#1 : BitVec 1)) nrziState (~~~nrziState)
  let feedOut :=
    Signal.mux (nrziEn === (1#1 : BitVec 1)) nextNrzi
      (Signal.mux (manchEn === (1#1 : BitVec 1)) (bitIn ^^^ nrziState) bitIn)
  let nextOnes :=
    Signal.mux (bitIn === (1#1 : BitVec 1))
      (Signal.mux (onesCnt === (6#3 : BitVec 3)) (Signal.lit dom 6#3) (onesCnt + (1#3 : BitVec 3)))
      (Signal.lit dom 0#3)
  let feedStuffReq : Signal dom (BitVec 1) :=
    Signal.mux (stuffEn === (1#1 : BitVec 1))
      (Signal.mux (nextOnes === (6#3 : BitVec 3)) (Signal.lit dom 1#1) (Signal.lit dom 0#1))
      (Signal.lit dom 0#1)
  let feedNrziState := Signal.mux (nrziEn === (1#1 : BitVec 1)) nextNrzi (~~~nrziState)
  let feedState : Signal dom (BitVec 48) :=
    pad ++ rxNrzi ++ feedStuffReq ++ feedOut ++ nextOnes ++ feedNrziState ++ mode ++ poly ++ nextCrc
  let feedResp : Signal dom (BitVec 18) :=
    nextCrcHi ++ nextCrcLo ++ feedStuffReq ++ feedOut

  -- NRZI_DEC
  let decBit : Signal dom (BitVec 1) :=
    Signal.mux (bitIn === rxNrzi) (Signal.lit dom 1#1) (Signal.lit dom 0#1)
  let decState : Signal dom (BitVec 48) :=
    pad ++ bitIn ++ stuffReq ++ decBit ++ onesCnt ++ nrziState ++ mode ++ poly ++ crc
  let decResp : Signal dom (BitVec 18) :=
    crcHi ++ crcLo ++ stuffReq ++ decBit

  -- STUFF_BIT
  let stuffNrzi := ~~~nrziState
  let stuffState : Signal dom (BitVec 48) :=
    pad ++ rxNrzi ++ (0#1 : BitVec 1) ++ stuffNrzi ++ (0#3 : BitVec 3) ++ stuffNrzi ++ mode ++ poly ++ crc
  let stuffResp : Signal dom (BitVec 18) :=
    crcHi ++ crcLo ++ (0#1 : BitVec 1) ++ stuffNrzi

  -- CRC_RAW
  let rawOut := nextCrc.map (BitVec.extractLsb' 0 1 ·)
  let rawState : Signal dom (BitVec 48) :=
    pad ++ rxNrzi ++ stuffReq ++ rawOut ++ onesCnt ++ nrziState ++ mode ++ poly ++ nextCrc
  let rawResp : Signal dom (BitVec 18) :=
    nextCrcHi ++ nextCrcLo ++ stuffReq ++ rawOut

  let activeOut : Signal dom (BitVec 66) :=
    hw_cond (defaultResp ++ stateBits)
      | (cmd === CodecCmd.RESET)     => resetResp ++ resetState
      | (cmd === CodecCmd.POLY_LO)   => defaultResp ++ polyLoState
      | (cmd === CodecCmd.POLY_HI)   => defaultResp ++ polyHiState
      | (cmd === CodecCmd.MODE)      => defaultResp ++ modeState
      | (cmd === CodecCmd.FEED)      => feedResp ++ feedState
      | (cmd === CodecCmd.NRZI_DEC)  => decResp ++ decState
      | (cmd === CodecCmd.STUFF_BIT) => stuffResp ++ stuffState
      | (cmd === CodecCmd.CRC_RAW)   => rawResp ++ rawState

  Signal.mux valid activeOut (defaultResp ++ stateBits)

/-- Sequential registered shared codec module (Sparkle `Signal.loop` + `Signal.register`). -/
def plumbCodec {dom : DomainConfig}
    (softRst : Signal dom Bool)
    (valid   : Signal dom Bool)
    (cmd     : Signal dom (BitVec 4))
    (dataIn  : Signal dom (BitVec 8))
    (bitIn   : Signal dom (BitVec 1)) : Signal dom (BitVec 48) :=
  Signal.loop fun stateBits =>
    let stepped := codecStepSig valid stateBits cmd dataIn bitIn
    let nextState := stepped.map (BitVec.extractLsb' 0 48 ·)
    Signal.register initCodecBits (Signal.mux softRst (Signal.lit dom initCodecBits) nextState)

#writeVerilogDesign codecStepSig "rtl/gen/plumb_codec_step.sv"
#writeVerilogDesign plumbCodec "rtl/gen/plumb_codec.sv"

end Plumb.RTL
