/-!
# 10BASE-T transmit serializer (`Plumb.Spec.EthTx`)

A small TX-only block that lets a lane send Ethernet at the 10BASE-T line rate (10 Mbit/s,
Manchester, a transition every 50 ns). Lanes hand it bytes with the existing `HOST_TX rd`
instruction: the block reads each lane's registered `hostTx` / `hostTxVld` (the signals the SPI
readback already uses), so there is no ISA change and nothing in the block feeds back into a lane.

The block
* prepends the preamble and SFD (`55 55 55 55 55 55 55 D5`) when the first byte arrives;
* Manchester-encodes every bit, LSB first, IEEE 802.3 polarity (first half `~b`, second half `b`);
* computes the IEEE 802.3 CRC-32 bit-serially (reflected, polynomial `0xEDB88320`, init all ones)
  and appends the complemented FCS when its holding register is empty at a byte boundary, so a
  frame ends when the lane stops feeding it;
* ends the frame with TP_IDL (TX+ high for five half-bit periods, about 250 ns), then releases
  the pins and waits 96 bit times (the inter-frame gap) before it starts another frame.

Half-bit lengths are configurable: `h1` cycles for the first half of a bit and `h2` for the second.
At 50 MHz, `(h1, h2) = (3, 2)` gives exactly 100 ns per bit (10 Mbit/s) with the mid-bit edge 10 ns
after the ideal point; at 40 MHz `(2, 2)` is exact; `(25, 25)` at 50 MHz is 1 Mbit/s.

Configuration (SPI command `0x9`, configuration mode only), word bits `[17:0]`:
`en[0] fcsEn[1] srcMask[5:2] ovLane[7:6] h1[12:8] h2[17:13]`. `srcMask` selects which lanes'
`HOST_TX` feed the block (lowest lane wins a tie). While a frame is on the wire the block drives
logical outputs 0 (TX+) and 1 (TX-) of lane `ovLane` and their output enables; the output crossbar
routes them to pads as usual. Between frames the lane owns those pins (normal link pulses stay in
firmware). Soft reset (`0x6`) clears the block's frame state but keeps its configuration; with
`en = 0` (the reset value) the block is idle and the chip's pins are exactly as without it.

The state is one 83-bit vector, the register the RTL holds:
`cfg[17:0] phase[20:18] hold[28:21] holdV[29] sh[37:30] bitIx[40:38] byteN[44:41] half[45]
cnt[50:46] crc[82:51]`, with `phase` 0 idle, 1 preamble/SFD, 2 data, 3 FCS, 4 TP_IDL, 5 gap.

`ethTxStep` is written in the same shape as its LambdaHDL expression (concatenations nest to
the right, as LambdaHDL's `++` does) (`Plumb.RTL.EthTx`) so the
two agree by definition (`ethTxStepExpr_eval`); what it *does* is proved separately
(`Plumb.Proofs.EthTxProofs`: bit timing, preamble, CRC).
-/

namespace Plumb.Spec

namespace EthTx
def cfg   (st : BitVec 83) : BitVec 18 := BitVec.extractLsb' 0 18 st
def phase (st : BitVec 83) : BitVec 3  := BitVec.extractLsb' 18 3 st
def hold  (st : BitVec 83) : BitVec 8  := BitVec.extractLsb' 21 8 st
def holdV (st : BitVec 83) : BitVec 1  := BitVec.extractLsb' 29 1 st
def sh    (st : BitVec 83) : BitVec 8  := BitVec.extractLsb' 30 8 st
def bitIx (st : BitVec 83) : BitVec 3  := BitVec.extractLsb' 38 3 st
def byteN (st : BitVec 83) : BitVec 4  := BitVec.extractLsb' 41 4 st
def half  (st : BitVec 83) : BitVec 1  := BitVec.extractLsb' 45 1 st
def cnt   (st : BitVec 83) : BitVec 5  := BitVec.extractLsb' 46 5 st
def crc   (st : BitVec 83) : BitVec 32 := BitVec.extractLsb' 51 32 st
def en    (st : BitVec 83) : Bool      := BitVec.extractLsb' 0 1 st == 1#1
def ovLane (st : BitVec 83) : BitVec 2 := BitVec.extractLsb' 6 2 st

/-- Pack the fields (inverse of the accessors above). -/
def pack (cfg : BitVec 18) (phase : BitVec 3) (hold : BitVec 8) (holdV : BitVec 1) (sh : BitVec 8)
    (bitIx : BitVec 3) (byteN : BitVec 4) (half : BitVec 1) (cnt : BitVec 5) (crc : BitVec 32) :
    BitVec 83 :=
  crc ++ (cnt ++ (half ++ (byteN ++ (bitIx ++ (sh ++ (holdV ++ (hold ++ (phase ++ cfg))))))))
end EthTx

/-- One bit of the reflected IEEE 802.3 CRC-32 (same function as `crcStep32 _ 0xEDB88320`). -/
def ethCrcStep (crc : BitVec 32) (b : BitVec 1) : BitVec 32 :=
  if (b ^^^ BitVec.extractLsb' 0 1 crc) == 1#1
  then (0#1 ++ BitVec.extractLsb' 1 31 crc) ^^^ 0xEDB88320#32
  else 0#1 ++ BitVec.extractLsb' 1 31 crc

/-- The block drives its pins: enabled and in preamble, data, FCS or TP_IDL. -/
def ethTxActive (st : BitVec 83) : Bool :=
  (BitVec.extractLsb' 0 1 st == 1#1) && !(BitVec.extractLsb' 18 3 st == 0#3) &&
    !(BitVec.extractLsb' 18 3 st == 5#3)

/-- TX+ level (TX- is its complement): high in TP_IDL, else the Manchester half of `sh[0]`. -/
def ethTxLine (st : BitVec 83) : BitVec 1 :=
  if BitVec.extractLsb' 18 3 st == 4#3 then 1#1
  else if BitVec.extractLsb' 45 1 st == 0#1 then ~~~(BitVec.extractLsb' 30 1 st)
  else BitVec.extractLsb' 30 1 st

/-- Replace logical outputs `4·ovLane` (TX+) and `4·ovLane + 1` (TX-) of a 16-bit lane vector
    (lane 3 in the top nibble) by `v` (bit 0 = TX+) while the block is active. -/
def ethOverride (st : BitVec 83) (base : BitVec 16) (v : BitVec 2) : BitVec 16 :=
  if ethTxActive st then
    (if BitVec.extractLsb' 6 2 st == 0#2 then BitVec.extractLsb' 2 14 base ++ v
     else if BitVec.extractLsb' 6 2 st == 1#2 then
       BitVec.extractLsb' 6 10 base ++ (v ++ BitVec.extractLsb' 0 4 base)
     else if BitVec.extractLsb' 6 2 st == 2#2 then
       BitVec.extractLsb' 10 6 base ++ (v ++ BitVec.extractLsb' 0 8 base)
     else BitVec.extractLsb' 14 2 base ++ (v ++ BitVec.extractLsb' 0 12 base))
  else base

/-- The pair the block drives: bit 0 is TX+, bit 1 is TX- (its complement). -/
def ethTxPair (st : BitVec 83) : BitVec 2 := ~~~(ethTxLine st) ++ ethTxLine st

/-- One clock edge of the serializer.
* `run`: chip in run mode (`ui_in[7] = 0`); like the lanes, the block is frozen in configuration mode.
* `cfgWr`, `cfgData`: SPI command `0x9` committed this cycle.
* `softRst`: SPI command `0x6` committed this cycle.
* `laneEn`, `vld`, `d0..d3`: the lane enables and each lane's registered `hostTxVld` / `hostTx`. -/
def ethTxStep (st : BitVec 83) (run cfgWr : Bool) (cfgData : BitVec 18) (softRst : Bool)
    (laneEn vld : BitVec 4) (d0 d1 d2 d3 : BitVec 8) : BitVec 83 :=
  let cfg   := BitVec.extractLsb' 0 18 st
  let phase := BitVec.extractLsb' 18 3 st
  let hold  := BitVec.extractLsb' 21 8 st
  let holdV := BitVec.extractLsb' 29 1 st
  let sh    := BitVec.extractLsb' 30 8 st
  let bitIx := BitVec.extractLsb' 38 3 st
  let byteN := BitVec.extractLsb' 41 4 st
  let half  := BitVec.extractLsb' 45 1 st
  let cnt   := BitVec.extractLsb' 46 5 st
  let crc   := BitVec.extractLsb' 51 32 st
  let en    := BitVec.extractLsb' 0 1 cfg == 1#1
  let fcsEn := BitVec.extractLsb' 1 1 cfg == 1#1
  let mask  := BitVec.extractLsb' 2 4 cfg
  let h1    := BitVec.extractLsb' 8 5 cfg
  let h2    := BitVec.extractLsb' 13 5 cfg
  -- a byte from the lanes
  let p     := mask &&& laneEn &&& vld
  let push  := !(p == 0#4)
  let pd    :=
    if BitVec.extractLsb' 0 1 p == 1#1 then d0
    else if BitVec.extractLsb' 1 1 p == 1#1 then d1
    else if BitVec.extractLsb' 2 1 p == 1#1 then d2
    else d3
  -- bit timer
  let idle    := phase == 0#3
  let isPre   := phase == 1#3
  let isData  := phase == 2#3
  let isFcs   := phase == 3#3
  let isIdl   := phase == 4#3
  let tick    := cnt == 0#5
  let endBit  := !idle && tick && half == 1#1 && !isIdl
  let endByte := endBit && bitIx == 7#3
  let crc1    := if endBit && isData then ethCrcStep crc (BitVec.extractLsb' 0 1 sh) else crc
  let shr     := 0#1 ++ BitVec.extractLsb' 1 7 sh
  -- byte boundaries
  let preDone  := isPre && byteN == 7#4
  let wantData := isData || preDone
  let consume  := endByte && wantData && holdV == 1#1
  let dataEnd  := endByte && wantData && holdV == 0#1
  let fcsNext  := isFcs && !(byteN == 3#4)
  let fcsEnd   := endByte && isFcs && byteN == 3#4
  let idlDone  := isIdl && tick && byteN == 4#4
  let gapDone  := endByte && phase == 5#3 && byteN == 11#4
  let start    := idle && holdV == 1#1
  let loadFcs  := (dataEnd && fcsEn) || (endByte && fcsNext)
  let phase' :=
    if start then 1#3
    else if consume then 2#3
    else if dataEnd && fcsEn then 3#3
    else if dataEnd || fcsEnd then 4#3
    else if idlDone then 5#3
    else if gapDone then 0#3
    else phase
  let sh' :=
    if start then 0x55#8
    else if endByte then
      (if isPre && byteN == 6#4 then 0xD5#8
       else if isPre && !(byteN == 7#4) then 0x55#8
       else if consume then hold
       else if loadFcs then ~~~(BitVec.extractLsb' 0 8 crc1)
       else shr)
    else if endBit then shr
    else sh
  let crc' :=
    if start then 0xFFFFFFFF#32
    else if loadFcs then 0#8 ++ BitVec.extractLsb' 8 24 crc1
    else crc1
  let bitIx' :=
    if start || idlDone then 0#3
    else if endBit then bitIx + 1#3
    else bitIx
  let byteN' :=
    if start || dataEnd || fcsEnd || consume || idlDone then 0#4
    else if endByte then byteN + 1#4
    else if isIdl && tick then byteN + 1#4
    else byteN
  let half' :=
    if start || idlDone then 0#1
    else if !idle && tick then ~~~half
    else half
  let cnt' :=
    if start || idlDone then h1 - 1#5
    else if !idle && tick then (if half == 0#1 then h2 - 1#5 else h1 - 1#5)
    else if !idle then cnt - 1#5
    else cnt
  let accept := push && (holdV == 0#1 || consume)
  let hold'  := if accept then pd else hold
  let holdV' := if accept then 1#1 else if consume then 0#1 else holdV
  let running :=
    crc' ++ (cnt' ++ (half' ++ (byteN' ++ (bitIx' ++ (sh' ++ (holdV' ++ (hold' ++ (phase' ++ cfg))))))))
  if cfgWr then BitVec.extractLsb' 18 65 st ++ cfgData
  else if softRst || !en then 0#65 ++ cfg
  else if !run then st
  else running

end Plumb.Spec
