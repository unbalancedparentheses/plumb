import LambdaHDL
import Plumb.Spec.Fifo

/-!
# LambdaHDL Non-Halting 4-Deep Streaming Host RX FIFO (`Plumb.RTL.Fifo`)

Synthesizable `LambdaHDL` hardware module (`PlumbRxFifo`) implementing the exact
39-bit circular ring FIFO specified in `Plumb.Spec.Fifo`. Proven bit-exact in
`Plumb.Proofs.FifoProofs`!
-/

namespace Plumb.RTL

open LambdaHDL HExpr

def packFifoExpr
    (buf0 buf1 buf2 buf3 : HExpr (.bv 8))
    (rdPtr wrPtr : HExpr (.bv 2))
    (cnt : HExpr (.bv 3)) : HExpr (.bv 39) :=
  ((((((cnt ++ wrPtr) ++ rdPtr) ++ buf3) ++ buf2) ++ buf1) ++ buf0)

/-- Combinational LambdaHDL expression computing `{valid[0], head[7:0], nextState[38:0]}`. -/
def rxFifoStepExpr
    (st : HExpr (.bv 39))
    (push : HExpr .bit)
    (pushData : HExpr (.bv 8))
    (pop : HExpr .bit) : HExpr (.bv 48) :=
  let buf0  := bvSlice st 0  8
  let buf1  := bvSlice st 8  8
  let buf2  := bvSlice st 16 8
  let buf3  := bvSlice st 24 8
  let rdPtr := bvSlice st 32 2
  let wrPtr := bvSlice st 34 2
  let cnt   := bvSlice st 36 3

  let notEmpty := ~~~(cnt === litBV 0#3)
  let valid    := HExpr.mux notEmpty (litBV 1#1) (litBV 0#1)
  let head     := mux4 rdPtr buf0 buf1 buf2 buf3

  let canPop  := pop &&& notEmpty
  let canPush := push &&& (~~~(cnt === litBV 4#3) ||| canPop)

  let buf0'  := HExpr.mux (canPush &&& (wrPtr === litBV 0#2)) pushData buf0
  let buf1'  := HExpr.mux (canPush &&& (wrPtr === litBV 1#2)) pushData buf1
  let buf2'  := HExpr.mux (canPush &&& (wrPtr === litBV 2#2)) pushData buf2
  let buf3'  := HExpr.mux (canPush &&& (wrPtr === litBV 3#2)) pushData buf3
  let wrPtr' := HExpr.mux canPush (wrPtr + litBV 1#2) wrPtr
  let rdPtr' := HExpr.mux canPop  (rdPtr + litBV 1#2) rdPtr
  let cnt'   :=
    HExpr.mux (canPush &&& ~~~canPop) (cnt + litBV 1#3)
      (HExpr.mux (~~~canPush &&& canPop) (cnt - litBV 1#3) cnt)

  let nextSt := packFifoExpr buf0' buf1' buf2' buf3' rdPtr' wrPtr' cnt'
  (valid ++ head) ++ nextSt

/-- Standalone combinational `LambdaHDL` module (`PlumbRxFifo`) instantiated 4× in `PlumbCore`. -/
def plumbRxFifoMod : HModule :=
  let step := (rxFifoStepExpr (bvRef 39 "state_in") (bitRef "push") (bvRef 8 "push_data") (bitRef "pop")).opt
  { name    := "PlumbRxFifo"
    inputs  :=
      [ { name := "state_in",  ty := .bv 39 }
      , { name := "push",      ty := .bit   }
      , { name := "push_data", ty := .bv 8  }
      , { name := "pop",       ty := .bit   } ]
    wires   := [ { name := "step_out", ty := .bv 48, expr := step } ]
    regs    := []
    rules   := []
    outputs :=
      [ { name := "next_state", ty := .bv 39, expr := bvSlice (bvRef 48 "step_out") 0  39 }
      , { name := "head",       ty := .bv 8,  expr := bvSlice (bvRef 48 "step_out") 39 8  }
      , { name := "valid",      ty := .bv 1,  expr := bvSlice (bvRef 48 "step_out") 47 1  } ] }

end Plumb.RTL
