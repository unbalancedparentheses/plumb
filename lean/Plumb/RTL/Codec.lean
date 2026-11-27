import LambdaHDL
import Plumb.Spec.Codec

/-!
# LambdaHDL Shared CRC / LFSR / Line-Codec Engine (`Plumb.RTL.Codec`)

Clean-sheet deeply-embedded `LambdaHDL` modules supporting up to 32-bit reflected CRC
(USB 1.1 CRC5/CRC16 + IEEE 802.3 Ethernet CRC-32), NRZI, bit-stuffing, and Manchester:
- `codecStepExpr`: combinational 98-bit `(resp18 ++ nextState80)` codec step
- `plumbCodecStepMod` (`PlumbCodecStep`): hierarchical combinational codec engine
- `plumbCodecMod` (`PlumbCodec`): standalone sequential codec module (for Lean induction & Yosys SAT)
-/

namespace Plumb.RTL

open LambdaHDL HExpr
open Plumb.Spec

/-- Initial reset state of the shared codec packed as `BitVec 80`. -/
def initCodecBits : BitVec 80 := packCodec {}

/-- Combinational 98-bit codec step expression (`resp18 ++ nextState80`) in `LambdaHDL` `HExpr`. -/
def codecStepExpr
    (valid     : HExpr .bit)
    (stateBits : HExpr (.bv 80))
    (cmd       : HExpr (.bv 4))
    (dataIn    : HExpr (.bv 8))
    (bitIn     : HExpr (.bv 1)) : HExpr (.bv 98) :=
  let crc       := HExpr.bvSlice stateBits 0  32
  let poly      := HExpr.bvSlice stateBits 32 32
  let mode      := HExpr.bvSlice stateBits 64 4
  let nrziState := HExpr.bvSlice stateBits 68 1
  let onesCnt   := HExpr.bvSlice stateBits 69 3
  let lastOut   := HExpr.bvSlice stateBits 72 1
  let stuffReq  := HExpr.bvSlice stateBits 73 1
  let rxNrzi    := HExpr.bvSlice stateBits 74 1
  let crc32En   := HExpr.bvSlice stateBits 75 1
  let pad       := HExpr.bvSlice stateBits 76 4

  let crcLo := HExpr.bvSlice crc 0  8
  let crcHi := HExpr.bvSlice crc 8  8
  let crcB2 := HExpr.bvSlice crc 16 8
  let crcB3 := HExpr.bvSlice crc 24 8
  let defaultResp := bvCat (bvCat (bvCat crcHi crcLo) stuffReq) lastOut
  let upperResp   := bvCat (bvCat (bvCat crcB3 crcB2) stuffReq) lastOut

  let packSt (c p : HExpr (.bv 32)) (m : HExpr (.bv 4)) (ns : HExpr (.bv 1))
      (oc : HExpr (.bv 3)) (lo sr rx c32 : HExpr (.bv 1)) : HExpr (.bv 80) :=
    bvCat (bvCat (bvCat (bvCat (bvCat (bvCat (bvCat (bvCat (bvCat pad c32) rx) sr) lo) oc) ns) m) p) c

  let packRes (c : HExpr (.bv 32)) (ob sr : HExpr (.bv 1)) : HExpr (.bv 18) :=
    bvCat (bvCat (bvCat (HExpr.bvSlice c 8 8) (HExpr.bvSlice c 0 8)) sr) ob

  -- RESET (USB 16/5-bit mode)
  let is16    := bvSlice mode 0 1 === litBV 1#1
  let initCrc := HExpr.mux is16 (litBV 0x0000FFFF#32) (litBV 0x0000001F#32)
  let resetSt := packSt initCrc poly mode (litBV 1#1) (litBV 0#3) (litBV 1#1) (litBV 0#1) (litBV 1#1) (litBV 0#1)
  let resetOut := bvCat (bvCat (bvCat (bvCat crcHi crcLo) (litBV 0#1)) (litBV 1#1)) resetSt

  -- RESET_32 (IEEE 802.3 Ethernet CRC-32 mode)
  let reset32St  := packSt (litBV 0xFFFFFFFF#32) (litBV 0xEDB88320#32) mode
                      (litBV 1#1) (litBV 0#3) (litBV 1#1) (litBV 0#1) (litBV 1#1) (litBV 1#1)
  let reset32Out := bvCat (bvCat (bvCat (bvCat crcHi crcLo) (litBV 0#1)) (litBV 1#1)) reset32St

  -- POLY_LO / POLY_HI / POLY_B2 / POLY_B3 / MODE
  let polyLoSt := packSt crc (bvCat (bvSlice poly 8 24) dataIn) mode nrziState onesCnt lastOut stuffReq rxNrzi crc32En
  let polyHiSt := packSt crc (bvCat (bvCat (bvSlice poly 16 16) dataIn) (bvSlice poly 0 8)) mode nrziState onesCnt lastOut stuffReq rxNrzi crc32En
  let polyB2St := packSt crc (bvCat (bvCat (bvSlice poly 24 8) dataIn) (bvSlice poly 0 16)) mode nrziState onesCnt lastOut stuffReq rxNrzi crc32En
  let polyB3St := packSt crc (bvCat dataIn (bvSlice poly 0 24)) mode nrziState onesCnt lastOut stuffReq rxNrzi crc32En
  let modeSt   := packSt crc poly (bvSlice dataIn 0 4) nrziState onesCnt lastOut stuffReq rxNrzi crc32En

  -- Shared 1-bit reflected 16/32-bit CRC step
  let is32       := crc32En === litBV 1#1
  let fb         := bitIn ^^^ bvSlice crc 0 1
  let shifted    := HExpr.mux (t := .bv 32) is32
                      (bvCat (litBV 0#1) (bvSlice crc 1 31))
                      (bvCat (litBV 0#17) (bvSlice crc 1 15))
  let effPoly    := HExpr.mux (t := .bv 32) is32
                      poly
                      (bvCat (litBV 0#16) (bvSlice poly 0 16))
  let steppedCrc := HExpr.mux (fb === litBV 1#1) (shifted ^^^ effPoly) shifted

  -- FEED (NRZI / Manchester / Bit-Stuffing + CRC)
  let nrziEn   := bvSlice mode 1 1 === litBV 1#1
  let stuffEn  := bvSlice mode 2 1 === litBV 1#1
  let manchEn  := bvSlice mode 3 1 === litBV 1#1
  let skipCrc  := ((bvSlice mode 1 1 === litBV 0#1) &&& manchEn) &&& (nrziState === litBV 0#1)
  let feedCrc  := HExpr.mux skipCrc crc steppedCrc
  let nextNrzi := HExpr.mux (bitIn === litBV 1#1) nrziState (~~~nrziState)
  let feedBit  := HExpr.mux nrziEn nextNrzi (HExpr.mux manchEn (bitIn ^^^ nrziState) bitIn)
  let nextOnes := HExpr.mux (bitIn === litBV 1#1)
                    (HExpr.mux (onesCnt === litBV 6#3) (litBV 6#3) (onesCnt + litBV 1#3))
                    (litBV 0#3)
  let reqBit   := HExpr.mux (stuffEn &&& (nextOnes === litBV 6#3)) (litBV 1#1) (litBV 0#1)
  let feedNs   := HExpr.mux nrziEn nextNrzi (~~~nrziState)
  let feedSt   := packSt feedCrc poly mode feedNs nextOnes feedBit reqBit rxNrzi crc32En
  let feedOut  := bvCat (packRes feedCrc feedBit reqBit) feedSt

  -- NRZI_DEC
  let decBit  := HExpr.mux (bitIn === rxNrzi) (litBV 1#1) (litBV 0#1)
  let decSt   := packSt crc poly mode nrziState onesCnt decBit stuffReq bitIn crc32En
  let decOut  := bvCat (bvCat (bvCat (bvCat crcHi crcLo) stuffReq) decBit) decSt

  -- STUFF_BIT
  let stfNs  := ~~~nrziState
  let stfSt  := packSt crc poly mode stfNs (litBV 0#3) stfNs (litBV 0#1) rxNrzi crc32En
  let stfOut := bvCat (bvCat (bvCat (bvCat crcHi crcLo) (litBV 0#1)) stfNs) stfSt

  -- CRC_RAW
  let rawBit := bvSlice steppedCrc 0 1
  let rawSt  := packSt steppedCrc poly mode nrziState onesCnt rawBit stuffReq rxNrzi crc32En
  let rawOut := bvCat (packRes steppedCrc rawBit stuffReq) rawSt

  let activeOut :=
    priorityMux
      [ (cmd === .litBV CodecCmd.RESET,     resetOut)
      , (cmd === .litBV CodecCmd.RESET_32,  reset32Out)
      , (cmd === .litBV CodecCmd.POLY_LO,   bvCat defaultResp polyLoSt)
      , (cmd === .litBV CodecCmd.POLY_HI,   bvCat defaultResp polyHiSt)
      , (cmd === .litBV CodecCmd.POLY_B2,   bvCat defaultResp polyB2St)
      , (cmd === .litBV CodecCmd.POLY_B3,   bvCat defaultResp polyB3St)
      , (cmd === .litBV CodecCmd.MODE,      bvCat defaultResp modeSt)
      , (cmd === .litBV CodecCmd.FEED,      feedOut)
      , (cmd === .litBV CodecCmd.NRZI_DEC,  decOut)
      , (cmd === .litBV CodecCmd.STUFF_BIT, stfOut)
      , (cmd === .litBV CodecCmd.CRC_RAW,   rawOut)
      , (cmd === .litBV CodecCmd.CRC_B2,    bvCat upperResp stateBits)
      , (cmd === .litBV CodecCmd.CRC_B3,    bvCat upperResp stateBits)
      ] (bvCat defaultResp stateBits)

  HExpr.mux valid activeOut (bvCat defaultResp stateBits)

/-- Hierarchical combinational codec step module (`PlumbCodecStep`). -/
def plumbCodecStepMod : HModule :=
  let stepped := codecStepExpr
    (bitRef "valid") (bvRef 80 "state_in") (bvRef 4 "cmd")
    (bvRef 8 "data_in") (bvRef 1 "bit_in")
  { name    := "PlumbCodecStep"
    inputs  :=
      [ { name := "valid",    ty := .bit }
      , { name := "state_in", ty := .bv 80 }
      , { name := "cmd",      ty := .bv 4 }
      , { name := "data_in",  ty := .bv 8 }
      , { name := "bit_in",   ty := .bv 1 } ]
    wires   := [ { name := "stepped", ty := .bv 98, expr := stepped } ]
    outputs :=
      [ { name := "next_state", ty := .bv 80, expr := .bvSlice (bvRef 98 "stepped") 0 80 }
      , { name := "resp",       ty := .bv 18, expr := .bvSlice (bvRef 98 "stepped") 80 18 } ] }

/-- Standalone sequential `PlumbCodec` module (for Lean sequential induction & Yosys SAT). -/
def plumbCodecMod : HModule :=
  let stepped := codecStepExpr
    (bitRef "valid") (bvRef 80 "state") (bvRef 4 "cmd")
    (bvRef 8 "data_in") (bvRef 1 "bit_in")
  { name    := "PlumbCodec"
    inputs  :=
      [ { name := "soft_rst", ty := .bit }
      , { name := "valid",    ty := .bit }
      , { name := "cmd",      ty := .bv 4 }
      , { name := "data_in",  ty := .bv 8 }
      , { name := "bit_in",   ty := .bv 1 } ]
    wires   := [ { name := "stepped", ty := .bv 98, expr := stepped } ]
    regs    := [ { name := "state", ty := .bv 80, init := initCodecBits } ]
    rules   :=
      [ { name    := "rule_step"
          guard   := .litBit true
          updates :=
            [ .setReg "state" (.bv 80)
                (.mux (bitRef "soft_rst") (.litBV initCodecBits) (.bvSlice (bvRef 98 "stepped") 0 80)) ] } ]
    outputs :=
      [ { name := "out",  ty := .bv 80, expr := bvRef 80 "state" }
      , { name := "resp", ty := .bv 18, expr := .bvSlice (bvRef 98 "stepped") 80 18 } ] }

end Plumb.RTL
