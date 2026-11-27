/-!
# Plumb Non-Halting 4-Deep Streaming Host RX FIFO Specification (`Plumb.Spec.Fifo`)

Models a compact 4-byte hardware circular ring FIFO (39 bits/lane) that accepts
`HOST_RX` pushes BOTH during configuration mode (`cfg_mode = 1`, SPI cmd `0x5`) AND
concurrently during live run mode (`cfg_mode = 0`, `stream_en = 1`) without pausing
any running lane — enabling arbitrary-length dynamic Ethernet, USB, and CAN streams!
-/

namespace Plumb.Spec

/-- 39-bit architectural state of one lane's 4-deep circular Host RX FIFO. -/
structure RxFifoState where
  buf0  : BitVec 8 := 0#8
  buf1  : BitVec 8 := 0#8
  buf2  : BitVec 8 := 0#8
  buf3  : BitVec 8 := 0#8
  rdPtr : BitVec 2 := 0#2
  wrPtr : BitVec 2 := 0#2
  cnt   : BitVec 3 := 0#3
  deriving Repr, BEq, DecidableEq

/-- Pack `RxFifoState` into canonical 39-bit vector. -/
def packRxFifo (f : RxFifoState) : BitVec 39 :=
  f.cnt ++ f.wrPtr ++ f.rdPtr ++ f.buf3 ++ f.buf2 ++ f.buf1 ++ f.buf0

/-- Unpack 39-bit vector into `RxFifoState`. -/
def unpackRxFifo (v : BitVec 39) : RxFifoState :=
  { buf0  := BitVec.extractLsb' 0  8 v
  , buf1  := BitVec.extractLsb' 8  8 v
  , buf2  := BitVec.extractLsb' 16 8 v
  , buf3  := BitVec.extractLsb' 24 8 v
  , rdPtr := BitVec.extractLsb' 32 2 v
  , wrPtr := BitVec.extractLsb' 34 2 v
  , cnt   := BitVec.extractLsb' 36 3 v
  }

/-- Combinational head byte at `rdPtr`. -/
def rxFifoHead (f : RxFifoState) : BitVec 8 :=
  if f.rdPtr == 0#2 then f.buf0
  else if f.rdPtr == 1#2 then f.buf1
  else if f.rdPtr == 2#2 then f.buf2
  else f.buf3

/-- Combinational non-empty valid bit (`cnt != 0`). -/
def rxFifoValid (f : RxFifoState) : BitVec 1 :=
  if f.cnt != 0#3 then 1#1 else 0#1

/-- Pure single-cycle transition of the 4-deep circular Host RX FIFO.
    Supports simultaneous push + pop on the exact same cycle (even when `cnt == 4`)! -/
def stepRxFifo (f : RxFifoState) (push : Bool) (pushData : BitVec 8) (pop : Bool) : RxFifoState :=
  let canPop  := pop && (f.cnt != 0#3)
  let canPush := push && ((f.cnt != 4#3) || canPop)
  let buf0'  := if canPush && (f.wrPtr == 0#2) then pushData else f.buf0
  let buf1'  := if canPush && (f.wrPtr == 1#2) then pushData else f.buf1
  let buf2'  := if canPush && (f.wrPtr == 2#2) then pushData else f.buf2
  let buf3'  := if canPush && (f.wrPtr == 3#2) then pushData else f.buf3
  let wrPtr' := if canPush then f.wrPtr + 1#2 else f.wrPtr
  let rdPtr' := if canPop  then f.rdPtr + 1#2 else f.rdPtr
  let cnt'   :=
    if canPush && !canPop then f.cnt + 1#3
    else if !canPush && canPop then f.cnt - 1#3
    else f.cnt
  { buf0 := buf0', buf1 := buf1', buf2 := buf2', buf3 := buf3'
  , rdPtr := rdPtr', wrPtr := wrPtr', cnt := cnt' }

/-- Bit-packed FIFO transition returning `{valid[0], head[7:0], nextState[38:0]}` (48 bits). -/
def stepRxFifoBits (stBits : BitVec 39) (push : Bool) (pushData : BitVec 8) (pop : Bool) : BitVec 48 :=
  let f := unpackRxFifo stBits
  let f' := stepRxFifo f push pushData pop
  rxFifoValid f ++ rxFifoHead f ++ packRxFifo f'

end Plumb.Spec
