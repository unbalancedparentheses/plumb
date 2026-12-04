import Plumb.Spec.Codec

/-!
# 10BASE-T transmit serializer, cycle model (`Plumb.Spec.EthTx`) — SPIKE

A small TX-only block that lets a lane send Ethernet at 10 Mbit/s. The lane hands it bytes with
the existing `HOST_TX rd` instruction (no ISA change: the block snoops the lane's registered
`hostTx`/`hostTxVld`, the same signals the SPI readback uses). The block

* prepends the preamble and SFD (`55 55 55 55 55 55 55 D5`),
* Manchester-encodes every bit, LSB first, IEEE 802.3 polarity (first half `~b`, second half `b`),
* computes the IEEE 802.3 CRC-32 bit-serially (`crcStep32`, fixed polynomial `0xEDB88320`) and
  appends the complemented FCS when its holding register is empty at a byte boundary
  (so the frame ends when the lane stops feeding it),
* ends with TP_IDL (line high for five half-bit periods, 250–260 ns), then releases the pins.

Half-bit lengths are configurable: `h1` cycles for the first half of a bit and `h2` for the second.
At 50 MHz `(h1, h2) = (3, 2)` gives exactly 100 ns per bit (10 Mbit/s) with the mid-bit edge 10 ns
late; at 40 MHz `(2, 2)` is exact; `(25, 25)` at 50 MHz reproduces today's 1 Mbit/s firmware rate.

Nothing in this block feeds back into any lane (it reads lanes and drives pins, like the output
crossbar), so lane isolation is untouched. Back-pressure is by firmware timing: the lane must
issue the next `HOST_TX` while the current byte is shifting (a 40-cycle window at 10 Mbit/s);
a push into a full holding register is dropped and sets the sticky `ovf` bit.

Configuration: SPI command `0x9` (configuration mode), word bits `[17:0]` are the config:
`en[0] fcsEn[1] srcMask[5:2] ovLane[7:6] h1[12:8] h2[17:13]`. While active the block drives
logical outputs 0 (TX+) and 1 (TX-) of lane `ovLane` (and their output enables); the output
crossbar routes them to any pad as usual. When idle the lane owns those pins (normal link pulses
stay in firmware).
-/

namespace Plumb.Spec

/-- 83-bit state of the serializer. -/
structure EthTxState where
  cfg   : BitVec 18 := 0#18
  phase : BitVec 3  := 0#3    -- 0 idle, 1 preamble/SFD, 2 data, 3 FCS, 4 TP_IDL
  hold  : BitVec 8  := 0#8
  holdV : BitVec 1  := 0#1
  sh    : BitVec 8  := 0#8
  bitIx : BitVec 3  := 0#3
  byteN : BitVec 3  := 0#3
  half  : BitVec 1  := 0#1    -- 0 first half-bit, 1 second half-bit
  cnt   : BitVec 5  := 0#5    -- cycles left in this half-bit, minus one
  crc   : BitVec 32 := 0#32
  ovf   : BitVec 1  := 0#1
  deriving Repr, BEq, DecidableEq

def packEthTx (e : EthTxState) : BitVec 83 :=
  e.ovf ++ e.crc ++ e.cnt ++ e.half ++ e.byteN ++ e.bitIx ++ e.sh ++ e.holdV ++ e.hold ++ e.phase ++ e.cfg

def unpackEthTx (v : BitVec 83) : EthTxState :=
  { cfg   := BitVec.extractLsb' 0  18 v
  , phase := BitVec.extractLsb' 18 3  v
  , hold  := BitVec.extractLsb' 21 8  v
  , holdV := BitVec.extractLsb' 29 1  v
  , sh    := BitVec.extractLsb' 30 8  v
  , bitIx := BitVec.extractLsb' 38 3  v
  , byteN := BitVec.extractLsb' 41 3  v
  , half  := BitVec.extractLsb' 44 1  v
  , cnt   := BitVec.extractLsb' 45 5  v
  , crc   := BitVec.extractLsb' 50 32 v
  , ovf   := BitVec.extractLsb' 82 1  v }

namespace EthTx
def en     (e : EthTxState) : Bool      := BitVec.extractLsb' 0 1 e.cfg == 1#1
def fcsEn  (e : EthTxState) : Bool      := BitVec.extractLsb' 1 1 e.cfg == 1#1
def srcMask (e : EthTxState) : BitVec 4 := BitVec.extractLsb' 2 4 e.cfg
def ovLane (e : EthTxState) : BitVec 2  := BitVec.extractLsb' 6 2 e.cfg
def h1     (e : EthTxState) : BitVec 5  := BitVec.extractLsb' 8 5 e.cfg
def h2     (e : EthTxState) : BitVec 5  := BitVec.extractLsb' 13 5 e.cfg
end EthTx

/-- The serializer is driving its pins. -/
def ethTxActive (e : EthTxState) : Bool := EthTx.en e && e.phase != 0#3

/-- TX+ line level (TX- is its complement). -/
def ethTxLine (e : EthTxState) : BitVec 1 :=
  if e.phase == 4#3 then 1#1
  else
    let b := BitVec.extractLsb' 0 1 e.sh
    if e.half == 0#1 then ~~~b else b

/-- Lane byte pushes this cycle: lowest-numbered lane in `srcMask` with `HOST_TX` valid wins. -/
def ethTxPush (mask laneEn vld : BitVec 4) (d0 d1 d2 d3 : BitVec 8) : Bool × BitVec 8 :=
  let p := mask &&& laneEn &&& vld
  let pd :=
    if BitVec.extractLsb' 0 1 p == 1#1 then d0
    else if BitVec.extractLsb' 1 1 p == 1#1 then d1
    else if BitVec.extractLsb' 2 1 p == 1#1 then d2
    else d3
  (p != 0#4, pd)

/-- One clock edge of the serializer.
* `run`: chip in run mode (`ui_in[7] = 0`); the block is frozen in configuration mode like the lanes.
* `cfgWr`/`cfgData`: SPI command `0x9` committed this cycle.
* `softRst`: SPI command `0x6` committed this cycle (clears everything but the configuration).
* `laneEn`, `vld`, `d0..d3`: lane enables and each lane's registered `hostTxVld`/`hostTx`. -/
def stepEthTx (e : EthTxState) (run cfgWr : Bool) (cfgData : BitVec 18) (softRst : Bool)
    (laneEn vld : BitVec 4) (d0 d1 d2 d3 : BitVec 8) : EthTxState :=
  if cfgWr then { e with cfg := cfgData }
  else if softRst || !EthTx.en e then { cfg := e.cfg }
  else if !run then e
  else
    let (push, pd) := ethTxPush (EthTx.srcMask e) laneEn vld d0 d1 d2 d3
    let idle   := e.phase == 0#3
    let tick   := e.cnt == 0#5
    let endBit := !idle && tick && e.half == 1#1 && e.phase != 4#3
    let endByte := endBit && e.bitIx == 7#3
    let b      := BitVec.extractLsb' 0 1 e.sh
    let crc1   := if endBit && e.phase == 2#3 then crcStep32 e.crc 0xEDB88320#32 b else e.crc
    let shr    := 0#1 ++ BitVec.extractLsb' 1 7 e.sh
    -- what happens at a byte boundary
    let preDone := e.phase == 1#3 && e.byteN == 7#3
    let wantData := (e.phase == 2#3) || preDone
    let consume := endByte && wantData && e.holdV == 1#1
    let dataEnd := endByte && wantData && e.holdV == 0#1
    let fcsNext := e.phase == 3#3 && e.byteN != 3#3
    let fcsEnd  := endByte && e.phase == 3#3 && e.byteN == 3#3
    let idleDone := e.phase == 4#3 && tick && e.byteN == 4#3
    let start := idle && e.holdV == 1#1
    let phase' :=
      if start then 1#3
      else if consume then 2#3
      else if dataEnd then (if EthTx.fcsEn e then 3#3 else 4#3)
      else if fcsEnd then 4#3
      else if idleDone then 0#3
      else e.phase
    let sh' :=
      if start then 0x55#8
      else if endByte then
        if e.phase == 1#3 && e.byteN == 6#3 then 0xD5#8
        else if e.phase == 1#3 && e.byteN != 7#3 then 0x55#8
        else if consume then e.hold
        else if (dataEnd && EthTx.fcsEn e) || (endByte && fcsNext) then ~~~(BitVec.extractLsb' 0 8 crc1)
        else shr
      else if endBit then shr
      else e.sh
    let crc' :=
      if start then 0xFFFFFFFF#32
      else if (dataEnd && EthTx.fcsEn e) || (endByte && fcsNext) then 0#8 ++ BitVec.extractLsb' 8 24 crc1
      else crc1
    let bitIx' := if start then 0#3 else if endBit then e.bitIx + 1#3 else e.bitIx
    let byteN' :=
      if start || dataEnd || fcsEnd || consume then 0#3
      else if endByte then e.byteN + 1#3
      else if e.phase == 4#3 && tick then e.byteN + 1#3
      else e.byteN
    let half' := if start then 0#1 else if !idle && tick then ~~~e.half else e.half
    let cnt' :=
      if start then EthTx.h1 e - 1#5
      else if !idle && tick then (if e.half == 0#1 then EthTx.h2 e - 1#5 else EthTx.h1 e - 1#5)
      else if !idle then e.cnt - 1#5
      else e.cnt
    let accept := push && (e.holdV == 0#1 || consume)
    let hold'  := if accept then pd else e.hold
    let holdV' := if accept then 1#1 else if consume then 0#1 else e.holdV
    let ovf'   := if push && !accept then 1#1 else e.ovf
    { e with phase := phase', hold := hold', holdV := holdV', sh := sh', bitIx := bitIx'
             byteN := byteN', half := half', cnt := cnt', crc := crc', ovf := ovf' }

/-- Bit-level step, the form the RTL is proved against. -/
def stepEthTxBits (st : BitVec 83) (run cfgWr : Bool) (cfgData : BitVec 18) (softRst : Bool)
    (laneEn vld : BitVec 4) (d0 d1 d2 d3 : BitVec 8) : BitVec 83 :=
  packEthTx (stepEthTx (unpackEthTx st) run cfgWr cfgData softRst laneEn vld d0 d1 d2 d3)

end Plumb.Spec
