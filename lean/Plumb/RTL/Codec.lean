import LambdaHDL
import Plumb.Spec.Codec

/-!
# LambdaHDL Shared CRC / LFSR / Line-Codec Engine (`Plumb.RTL.Codec`)

Clean-sheet deeply-embedded `LambdaHDL` modules:
- `codecStepExpr`: combinational 66-bit `(resp18 ++ nextState48)` codec step
- `plumbCodecStepMod` (`PlumbCodecStep`): hierarchical combinational codec engine
- `plumbCodecMod` (`PlumbCodec`): standalone sequential codec module (for Lean induction & Yosys SAT)
-/

namespace Plumb.RTL

open LambdaHDL HExpr
open Plumb.Spec

/-- Initial reset state of the shared codec packed as `BitVec 48`. -/
def initCodecBits : BitVec 48 := packCodec {}

/-- Combinational 66-bit codec step expression (`resp18 ++ nextState48`) in `LambdaHDL` `HExpr`. -/
def codecStepExpr
    (valid     : HExpr .bit)
    (stateBits : HExpr (.bv 48))
    (cmd       : HExpr (.bv 4))
    (dataIn    : HExpr (.bv 8))
    (bitIn     : HExpr (.bv 1)) : HExpr (.bv 66) :=
  let crc       := HExpr.bvSlice stateBits 0  16
  let poly      := HExpr.bvSlice stateBits 16 16
  let mode      := HExpr.bvSlice stateBits 32 4
  let nrziState := HExpr.bvSlice stateBits 36 1
  let onesCnt   := HExpr.bvSlice stateBits 37 3
  let lastOut   := HExpr.bvSlice stateBits 40 1
  let stuffReq  := HExpr.bvSlice stateBits 41 1
  let rxNrzi    := HExpr.bvSlice stateBits 42 1
  let pad       := HExpr.bvSlice stateBits 43 5

  let crcLo := HExpr.bvSlice crc 0 8
  let crcHi := HExpr.bvSlice crc 8 8
  let defaultResp := bvCat (bvCat (bvCat crcHi crcLo) stuffReq) lastOut

  let packSt (c p : HExpr (.bv 16)) (m : HExpr (.bv 4)) (ns : HExpr (.bv 1))
      (oc : HExpr (.bv 3)) (lo sr rx : HExpr (.bv 1)) : HExpr (.bv 48) :=
    bvCat (bvCat (bvCat (bvCat (bvCat (bvCat (bvCat (bvCat pad rx) sr) lo) oc) ns) m) p) c

  let packRes (c : HExpr (.bv 16)) (ob sr : HExpr (.bv 1)) : HExpr (.bv 18) :=
    bvCat (bvCat (bvCat (HExpr.bvSlice c 8 8) (HExpr.bvSlice c 0 8)) sr) ob

  -- RESET
  let is16    := bvSlice mode 0 1 === litBV 1#1
  let initCrc := HExpr.mux is16 (litBV 0xFFFF#16) (litBV 0x001F#16)
  let resetSt := packSt initCrc poly mode (litBV 1#1) (litBV 0#3) (litBV 1#1) (litBV 0#1) (litBV 1#1)
  let resetOut := bvCat (bvCat (bvCat crcHi crcLo) (litBV 0#1)) (litBV 1#1) |> fun r => bvCat r resetSt

  -- POLY_LO / POLY_HI / MODE
  let polyLoSt := packSt crc (bvCat (bvSlice poly 8 8) dataIn) mode nrziState onesCnt lastOut stuffReq rxNrzi
  let polyHiSt := packSt crc (bvCat dataIn (bvSlice poly 0 8)) mode nrziState onesCnt lastOut stuffReq rxNrzi
  let modeSt   := packSt crc poly (bvSlice dataIn 0 4) nrziState onesCnt lastOut stuffReq rxNrzi

  -- Shared 1-bit reflected CRC step
  let fb      := bitIn ^^^ bvSlice crc 0 1
  let shifted := bvCat (litBV 0#1) (bvSlice crc 1 15)
  let nextCrc := HExpr.mux (fb === litBV 1#1) (shifted ^^^ poly) shifted

  -- FEED
  let nrziEn   := bvSlice mode 1 1 === litBV 1#1
  let stuffEn  := bvSlice mode 2 1 === litBV 1#1
  let manchEn  := bvSlice mode 3 1 === litBV 1#1
  let nextNrzi := HExpr.mux (bitIn === litBV 1#1) nrziState (~~~nrziState)
  let feedBit  := HExpr.mux nrziEn nextNrzi (HExpr.mux manchEn (bitIn ^^^ nrziState) bitIn)
  let nextOnes := HExpr.mux (bitIn === litBV 1#1)
                    (HExpr.mux (onesCnt === litBV 6#3) (litBV 6#3) (onesCnt + litBV 1#3))
                    (litBV 0#3)
  let reqBit   := HExpr.mux (stuffEn &&& (nextOnes === litBV 6#3)) (litBV 1#1) (litBV 0#1)
  let feedNs   := HExpr.mux nrziEn nextNrzi (~~~nrziState)
  let feedSt   := packSt nextCrc poly mode feedNs nextOnes feedBit reqBit rxNrzi
  let feedOut  := bvCat (packRes nextCrc feedBit reqBit) feedSt

  -- NRZI_DEC
  let decBit  := HExpr.mux (bitIn === rxNrzi) (litBV 1#1) (litBV 0#1)
  let decSt   := packSt crc poly mode nrziState onesCnt decBit stuffReq bitIn
  let decOut  := bvCat (bvCat (bvCat crcHi crcLo) (bvCat stuffReq decBit)) decSt

  -- STUFF_BIT
  let stfNs  := ~~~nrziState
  let stfSt  := packSt crc poly mode stfNs (litBV 0#3) stfNs (litBV 0#1) rxNrzi
  let stfOut := bvCat (bvCat (bvCat crcHi crcLo) (bvCat (litBV 0#1) stfNs)) stfSt

  -- CRC_RAW
  let rawBit := bvSlice nextCrc 0 1
  let rawSt  := packSt nextCrc poly mode nrziState onesCnt rawBit stuffReq rxNrzi
  let rawOut := bvCat (packRes nextCrc rawBit stuffReq) rawSt

  let activeOut :=
    priorityMux
      [ (cmd === .litBV CodecCmd.RESET,     resetOut)
      , (cmd === .litBV CodecCmd.POLY_LO,   defaultResp ++ polyLoSt)
      , (cmd === .litBV CodecCmd.POLY_HI,   defaultResp ++ polyHiSt)
      , (cmd === .litBV CodecCmd.MODE,      defaultResp ++ modeSt)
      , (cmd === .litBV CodecCmd.FEED,      feedOut)
      , (cmd === .litBV CodecCmd.NRZI_DEC,  decOut)
      , (cmd === .litBV CodecCmd.STUFF_BIT, stfOut)
      , (cmd === .litBV CodecCmd.CRC_RAW,   rawOut)
      ] (defaultResp ++ stateBits)

  HExpr.mux valid activeOut (defaultResp ++ stateBits)

/-- Hierarchical combinational codec step module (`PlumbCodecStep`). -/
def plumbCodecStepMod : HModule :=
  let stepped := codecStepExpr
    (bitRef "valid") (bvRef 48 "state_in") (bvRef 4 "cmd")
    (bvRef 8 "data_in") (bvRef 1 "bit_in")
  { name    := "PlumbCodecStep"
    inputs  :=
      [ { name := "valid",    ty := .bit }
      , { name := "state_in", ty := .bv 48 }
      , { name := "cmd",      ty := .bv 4 }
      , { name := "data_in",  ty := .bv 8 }
      , { name := "bit_in",   ty := .bv 1 } ]
    wires   := [ { name := "stepped", ty := .bv 66, expr := stepped } ]
    outputs :=
      [ { name := "next_state", ty := .bv 48, expr := .bvSlice (bvRef 66 "stepped") 0 48 }
      , { name := "resp",       ty := .bv 18, expr := .bvSlice (bvRef 66 "stepped") 48 18 } ] }

/-- Standalone sequential `PlumbCodec` module (for Lean sequential induction & Yosys SAT). -/
def plumbCodecMod : HModule :=
  let stepped := codecStepExpr
    (bitRef "valid") (bvRef 48 "state") (bvRef 4 "cmd")
    (bvRef 8 "data_in") (bvRef 1 "bit_in")
  { name    := "PlumbCodec"
    inputs  :=
      [ { name := "soft_rst", ty := .bit }
      , { name := "valid",    ty := .bit }
      , { name := "cmd",      ty := .bv 4 }
      , { name := "data_in",  ty := .bv 8 }
      , { name := "bit_in",   ty := .bv 1 } ]
    wires   := [ { name := "stepped", ty := .bv 66, expr := stepped } ]
    regs    := [ { name := "state", ty := .bv 48, init := initCodecBits } ]
    rules   :=
      [ { name    := "rule_step"
          guard   := .litBit true
          updates :=
            [ .setReg "state" (.bv 48)
                (.mux (bitRef "soft_rst") (.litBV initCodecBits) (.bvSlice (bvRef 66 "stepped") 0 48)) ] } ]
    outputs :=
      [ { name := "out",  ty := .bv 48, expr := bvRef 48 "state" }
      , { name := "resp", ty := .bv 18, expr := .bvSlice (bvRef 66 "stepped") 48 18 } ] }

end Plumb.RTL
