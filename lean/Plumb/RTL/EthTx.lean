import LambdaHDL
import Plumb.Spec.EthTx

/-!
# LambdaHDL 10BASE-T transmit serializer (`Plumb.RTL.EthTx`) — SPIKE

`PlumbEthTxStep`: combinational next-state of the 83-bit serializer state (`Plumb.Spec.EthTx`),
instantiated once in `PlumbCore` (variant `plumbDesignEth`). Proved equal to `stepEthTxBits` in
`Plumb.Proofs.EthTxProofs`.
-/

namespace Plumb.RTL

open LambdaHDL HExpr
open Plumb.Spec

/-- Bit-serial reflected CRC-32 step with the fixed IEEE 802.3 polynomial. -/
def crc32StepExpr (crc : HExpr (.bv 32)) (b : HExpr (.bv 1)) : HExpr (.bv 32) :=
  let fb := (b ^^^ bvSlice crc 0 1) === litBV 1#1
  let shifted := litBV 0#1 ++ bvSlice crc 1 31
  HExpr.mux fb (shifted ^^^ litBV 0xEDB88320#32) shifted

/-- TX+ level of a packed serializer state. -/
def ethTxLineExpr (st : HExpr (.bv 83)) : HExpr (.bv 1) :=
  let phase := bvSlice st 18 3
  let sh    := bvSlice st 30 8
  let half  := bvSlice st 44 1
  let b     := bvSlice sh 0 1
  HExpr.mux (phase === litBV 4#3) (litBV 1#1) (HExpr.mux (half === litBV 0#1) (~~~b) b)

/-- The serializer drives its pins. -/
def ethTxActiveExpr (st : HExpr (.bv 83)) : HExpr .bit :=
  (bvSlice st 0 1 === litBV 1#1) &&& ~~~(bvSlice st 18 3 === litBV 0#3)

def ethTxStepExpr (st : HExpr (.bv 83)) (run cfgWr : HExpr .bit) (cfgData : HExpr (.bv 18))
    (softRst : HExpr .bit) (laneEn vld : HExpr (.bv 4)) (d0 d1 d2 d3 : HExpr (.bv 8)) :
    HExpr (.bv 83) :=
  let cfg   := bvSlice st 0 18
  let phase := bvSlice st 18 3
  let hold  := bvSlice st 21 8
  let holdV := bvSlice st 29 1
  let sh    := bvSlice st 30 8
  let bitIx := bvSlice st 38 3
  let byteN := bvSlice st 41 3
  let half  := bvSlice st 44 1
  let cnt   := bvSlice st 45 5
  let crc   := bvSlice st 50 32
  let ovf   := bvSlice st 82 1
  let en    := bvSlice cfg 0 1 === litBV 1#1
  let fcsEn := bvSlice cfg 1 1 === litBV 1#1
  let mask  := bvSlice cfg 2 4
  let h1    := bvSlice cfg 8 5
  let h2    := bvSlice cfg 13 5
  let pack (ph : HExpr (.bv 3)) (hd : HExpr (.bv 8)) (hv : HExpr (.bv 1)) (s : HExpr (.bv 8))
      (bi by_ : HExpr (.bv 3)) (hf : HExpr (.bv 1)) (cn : HExpr (.bv 5)) (cr : HExpr (.bv 32))
      (ov : HExpr (.bv 1)) : HExpr (.bv 83) :=
    ov ++ cr ++ cn ++ hf ++ by_ ++ bi ++ s ++ hv ++ hd ++ ph ++ cfg
  -- push
  let p     := mask &&& laneEn &&& vld
  let push  := ~~~(p === litBV 0#4)
  let pd    := priorityMux
    [ (bvSlice p 0 1 === litBV 1#1, d0)
    , (bvSlice p 1 1 === litBV 1#1, d1)
    , (bvSlice p 2 1 === litBV 1#1, d2) ] d3
  let idle    := phase === litBV 0#3
  let isPre   := phase === litBV 1#3
  let isData  := phase === litBV 2#3
  let isFcs   := phase === litBV 3#3
  let isIdl   := phase === litBV 4#3
  let tick    := cnt === litBV 0#5
  let endBit  := ~~~idle &&& tick &&& (half === litBV 1#1) &&& ~~~isIdl
  let endByte := endBit &&& (bitIx === litBV 7#3)
  let b       := bvSlice sh 0 1
  let crc1    := HExpr.mux (endBit &&& isData) (crc32StepExpr crc b) crc
  let shr     := litBV 0#1 ++ bvSlice sh 1 7
  let preDone := isPre &&& (byteN === litBV 7#3)
  let wantData := isData ||| preDone
  let consume := endByte &&& wantData &&& (holdV === litBV 1#1)
  let dataEnd := endByte &&& wantData &&& (holdV === litBV 0#1)
  let fcsNext := isFcs &&& ~~~(byteN === litBV 3#3)
  let fcsEnd  := endByte &&& isFcs &&& (byteN === litBV 3#3)
  let idleDone := isIdl &&& tick &&& (byteN === litBV 4#3)
  let start   := idle &&& (holdV === litBV 1#1)
  let loadFcs := (dataEnd &&& fcsEn) ||| (endByte &&& fcsNext)
  let phase' := priorityMux
    [ (start, litBV 1#3), (consume, litBV 2#3)
    , (dataEnd, HExpr.mux fcsEn (litBV 3#3) (litBV 4#3))
    , (fcsEnd, litBV 4#3), (idleDone, litBV 0#3) ] phase
  let sh' := priorityMux
    [ (start, litBV 0x55#8)
    , (endByte, priorityMux
        [ (isPre &&& (byteN === litBV 6#3), litBV 0xD5#8)
        , (isPre &&& ~~~(byteN === litBV 7#3), litBV 0x55#8)
        , (consume, hold)
        , (loadFcs, ~~~(bvSlice crc1 0 8)) ] shr)
    , (endBit, shr) ] sh
  let crc' := priorityMux
    [ (start, litBV 0xFFFFFFFF#32)
    , (loadFcs, litBV 0#8 ++ bvSlice crc1 8 24) ] crc1
  let bitIx' := priorityMux [ (start, litBV 0#3), (endBit, bitIx + litBV 1#3) ] bitIx
  let byteN' := priorityMux
    [ (start ||| dataEnd ||| fcsEnd ||| consume, litBV 0#3)
    , (endByte, byteN + litBV 1#3)
    , (isIdl &&& tick, byteN + litBV 1#3) ] byteN
  let half' := priorityMux [ (start, litBV 0#1), (~~~idle &&& tick, ~~~half) ] half
  let cnt' := priorityMux
    [ (start, h1 - litBV 1#5)
    , (~~~idle &&& tick, HExpr.mux (half === litBV 0#1) (h2 - litBV 1#5) (h1 - litBV 1#5))
    , (~~~idle, cnt - litBV 1#5) ] cnt
  let accept := push &&& ((holdV === litBV 0#1) ||| consume)
  let hold'  := HExpr.mux accept pd hold
  let holdV' := priorityMux [ (accept, litBV 1#1), (consume, litBV 0#1) ] holdV
  let ovf'   := HExpr.mux (push &&& ~~~accept) (litBV 1#1) ovf
  let running := pack phase' hold' holdV' sh' bitIx' byteN' half' cnt' crc' ovf'
  let cleared : HExpr (.bv 83) := litBV 0#65 ++ cfg
  priorityMux
    [ (cfgWr, bvSlice st 18 65 ++ cfgData)
    , (softRst ||| ~~~en, cleared)
    , (~~~run, st) ] running

/-- Combinational serializer step module, instantiated once in `PlumbCore` (Eth variant). -/
def plumbEthTxStepMod : HModule :=
  let step := ethTxStepExpr (bvRef 83 "state_in") (bitRef "run") (bitRef "cfg_wr")
    (bvRef 18 "cfg_data") (bitRef "soft_rst") (bvRef 4 "lane_en") (bvRef 4 "vld")
    (bvRef 8 "d0") (bvRef 8 "d1") (bvRef 8 "d2") (bvRef 8 "d3")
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
    outputs := [ { name := "next_state", ty := .bv 83, expr := step } ] }

end Plumb.RTL
