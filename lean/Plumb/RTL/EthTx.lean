import LambdaHDL
import Plumb.Spec.EthTx

/-!
# LambdaHDL 10BASE-T transmit serializer (`Plumb.RTL.EthTx`)

`PlumbEthTxStep` is the combinational next state of the 83-bit serializer register
(`Plumb.Spec.EthTx`); `PlumbCore` holds the register (`eth_st`), instantiates this module once
(`u_eth`) and applies `ethOverrideExpr` to its lane output and output-enable vectors.

Every expression here is written in the same shape as its spec function, so evaluation is the
spec by definition (`Plumb.Proofs.EthTxProofs.ethTxStepExpr_eval` and friends, kernel-checked).
-/

namespace Plumb.RTL

open LambdaHDL HExpr
open Plumb.Spec

/-- One bit of the reflected IEEE 802.3 CRC-32 (`ethCrcStep`). -/
def ethCrcStepExpr (crc : HExpr (.bv 32)) (b : HExpr (.bv 1)) : HExpr (.bv 32) :=
  HExpr.mux ((b ^^^ bvSlice crc 0 1) === litBV 1#1)
    ((litBV 0#1 ++ bvSlice crc 1 31) ^^^ litBV 0xEDB88320#32)
    (litBV 0#1 ++ bvSlice crc 1 31)

/-- `ethTxActive`. -/
def ethTxActiveExpr (st : HExpr (.bv 83)) : HExpr .bit :=
  (bvSlice st 0 1 === litBV 1#1) &&& ~~~(bvSlice st 18 3 === litBV 0#3) &&&
    ~~~(bvSlice st 18 3 === litBV 5#3)

/-- `ethTxLine`. -/
def ethTxLineExpr (st : HExpr (.bv 83)) : HExpr (.bv 1) :=
  HExpr.mux (bvSlice st 18 3 === litBV 4#3) (litBV 1#1)
    (HExpr.mux (bvSlice st 45 1 === litBV 0#1) (~~~(bvSlice st 30 1)) (bvSlice st 30 1))

/-- `ethTxPair`. -/
def ethTxPairExpr (st : HExpr (.bv 83)) : HExpr (.bv 2) :=
  ~~~(ethTxLineExpr st) ++ ethTxLineExpr st

/-- `ethOverride`. -/
def ethOverrideExpr (st : HExpr (.bv 83)) (base : HExpr (.bv 16)) (v : HExpr (.bv 2)) :
    HExpr (.bv 16) :=
  HExpr.mux (ethTxActiveExpr st)
    (HExpr.mux (bvSlice st 6 2 === litBV 0#2) (bvSlice base 2 14 ++ v)
      (HExpr.mux (bvSlice st 6 2 === litBV 1#2) (bvSlice base 6 10 ++ v ++ bvSlice base 0 4)
        (HExpr.mux (bvSlice st 6 2 === litBV 2#2) (bvSlice base 10 6 ++ v ++ bvSlice base 0 8)
          (bvSlice base 14 2 ++ v ++ bvSlice base 0 12))))
    base

/-- `ethTxStep`. -/
def ethTxStepExpr (st : HExpr (.bv 83)) (run cfgWr : HExpr .bit) (cfgData : HExpr (.bv 18))
    (softRst : HExpr .bit) (laneEn vld : HExpr (.bv 4)) (d0 d1 d2 d3 : HExpr (.bv 8)) :
    HExpr (.bv 83) :=
  let cfg   := bvSlice st 0 18
  let phase := bvSlice st 18 3
  let hold  := bvSlice st 21 8
  let holdV := bvSlice st 29 1
  let sh    := bvSlice st 30 8
  let bitIx := bvSlice st 38 3
  let byteN := bvSlice st 41 4
  let half  := bvSlice st 45 1
  let cnt   := bvSlice st 46 5
  let crc   := bvSlice st 51 32
  let en    := bvSlice cfg 0 1 === litBV 1#1
  let fcsEn := bvSlice cfg 1 1 === litBV 1#1
  let mask  := bvSlice cfg 2 4
  let h1    := bvSlice cfg 8 5
  let h2    := bvSlice cfg 13 5
  let p     := mask &&& laneEn &&& vld
  let push  := ~~~(p === litBV 0#4)
  let pd    :=
    HExpr.mux (bvSlice p 0 1 === litBV 1#1) d0
      (HExpr.mux (bvSlice p 1 1 === litBV 1#1) d1
        (HExpr.mux (bvSlice p 2 1 === litBV 1#1) d2 d3))
  let idle    := phase === litBV 0#3
  let isPre   := phase === litBV 1#3
  let isData  := phase === litBV 2#3
  let isFcs   := phase === litBV 3#3
  let isIdl   := phase === litBV 4#3
  let tick    := cnt === litBV 0#5
  let endBit  := ~~~idle &&& tick &&& (half === litBV 1#1) &&& ~~~isIdl
  let endByte := endBit &&& (bitIx === litBV 7#3)
  let crc1    := HExpr.mux (endBit &&& isData) (ethCrcStepExpr crc (bvSlice sh 0 1)) crc
  let shr     := litBV 0#1 ++ bvSlice sh 1 7
  let preDone  := isPre &&& (byteN === litBV 7#4)
  let wantData := isData ||| preDone
  let consume  := endByte &&& wantData &&& (holdV === litBV 1#1)
  let dataEnd  := endByte &&& wantData &&& (holdV === litBV 0#1)
  let fcsNext  := isFcs &&& ~~~(byteN === litBV 3#4)
  let fcsEnd   := endByte &&& isFcs &&& (byteN === litBV 3#4)
  let idlDone  := isIdl &&& tick &&& (byteN === litBV 4#4)
  let gapDone  := endByte &&& (phase === litBV 5#3) &&& (byteN === litBV 11#4)
  let start    := idle &&& (holdV === litBV 1#1)
  let loadFcs  := (dataEnd &&& fcsEn) ||| (endByte &&& fcsNext)
  let phase' :=
    HExpr.mux start (litBV 1#3)
      (HExpr.mux consume (litBV 2#3)
        (HExpr.mux (dataEnd &&& fcsEn) (litBV 3#3)
          (HExpr.mux (dataEnd ||| fcsEnd) (litBV 4#3)
            (HExpr.mux idlDone (litBV 5#3)
              (HExpr.mux gapDone (litBV 0#3) phase)))))
  let sh' :=
    HExpr.mux start (litBV 0x55#8)
      (HExpr.mux endByte
        (HExpr.mux (isPre &&& (byteN === litBV 6#4)) (litBV 0xD5#8)
          (HExpr.mux (isPre &&& ~~~(byteN === litBV 7#4)) (litBV 0x55#8)
            (HExpr.mux consume hold
              (HExpr.mux loadFcs (~~~(bvSlice crc1 0 8)) shr))))
        (HExpr.mux endBit shr sh))
  let crc' :=
    HExpr.mux start (litBV 0xFFFFFFFF#32)
      (HExpr.mux loadFcs (litBV 0#8 ++ bvSlice crc1 8 24) crc1)
  let bitIx' :=
    HExpr.mux (start ||| idlDone) (litBV 0#3)
      (HExpr.mux endBit (bitIx + litBV 1#3) bitIx)
  let byteN' :=
    HExpr.mux (start ||| dataEnd ||| fcsEnd ||| consume ||| idlDone) (litBV 0#4)
      (HExpr.mux endByte (byteN + litBV 1#4)
        (HExpr.mux (isIdl &&& tick) (byteN + litBV 1#4) byteN))
  let half' :=
    HExpr.mux (start ||| idlDone) (litBV 0#1)
      (HExpr.mux (~~~idle &&& tick) (~~~half) half)
  let cnt' :=
    HExpr.mux (start ||| idlDone) (h1 - litBV 1#5)
      (HExpr.mux (~~~idle &&& tick)
        (HExpr.mux (half === litBV 0#1) (h2 - litBV 1#5) (h1 - litBV 1#5))
        (HExpr.mux (~~~idle) (cnt - litBV 1#5) cnt))
  let accept := push &&& ((holdV === litBV 0#1) ||| consume)
  let hold'  := HExpr.mux accept pd hold
  let holdV' := HExpr.mux accept (litBV 1#1) (HExpr.mux consume (litBV 0#1) holdV)
  let running :=
    crc' ++ cnt' ++ half' ++ byteN' ++ bitIx' ++ sh' ++ holdV' ++ hold' ++ phase' ++ cfg
  HExpr.mux cfgWr (bvSlice st 18 65 ++ cfgData)
    (HExpr.mux (softRst ||| ~~~en) (litBV 0#65 ++ cfg)
      (HExpr.mux (~~~run) st running))

/-- Combinational serializer step, instantiated once in `PlumbCore` as `u_eth`. -/
def plumbEthTxStepMod : HModule :=
  { name    := "PlumbEthTxStep"
    inputs  :=
      [ { name := "state_in", ty := .bv 83 }
      , { name := "run",      ty := .bit }
      , { name := "cfg_wr",   ty := .bit }
      , { name := "cfg_data", ty := .bv 18 }
      , { name := "soft_rst", ty := .bit }
      , { name := "lane_en",  ty := .bv 4 }
      , { name := "vld",      ty := .bv 4 }
      , { name := "d0",       ty := .bv 8 }
      , { name := "d1",       ty := .bv 8 }
      , { name := "d2",       ty := .bv 8 }
      , { name := "d3",       ty := .bv 8 } ]
    wires   := []
    regs    := []
    rules   := []
    outputs :=
      [ { name := "next_state", ty := .bv 83
          expr := ethTxStepExpr (bvRef 83 "state_in") (bitRef "run") (bitRef "cfg_wr")
            (bvRef 18 "cfg_data") (bitRef "soft_rst") (bvRef 4 "lane_en") (bvRef 4 "vld")
            (bvRef 8 "d0") (bvRef 8 "d1") (bvRef 8 "d2") (bvRef 8 "d3") } ] }

end Plumb.RTL
