import Plumb.Spec.System
import Plumb.Spec.EthTx

/-!
# The chip with its 10BASE-T transmit serializer (`Plumb.Spec.SystemEth`)

`ChipStateEth` is `ChipState` plus the serializer's 83-bit register (`Plumb.Spec.EthTx`).
`stepChipEth` steps the chip with `stepChip`, unchanged, and the serializer alongside it: the
serializer only reads chip state (the lane enables and each lane's registered `HOST_TX` byte and
valid bit) and the SPI command being committed, and nothing in `ChipState` reads the serializer.
So `(stepChipEth S ..).chip = stepChip S.chip ..` holds by definition and every theorem about
`stepChip` (lane isolation, boot-to-pins, the firmware proofs) carries over unchanged.

The only place the serializer shows is the pins: `chipOutputsEth` is `chipOutputs` with the
serializer's TX+/TX- pair (and output enables) substituted for one lane's logical outputs 0 and 1
while a frame is on the wire, before the output crossbar. When the serializer is idle (in
particular whenever it is disabled, its reset state) the pins are exactly `chipOutputs`
(`chipOutputsEth_idle`).
-/

namespace Plumb.Spec

/-- Full chip state: the existing chip plus the serializer register. -/
structure ChipStateEth where
  chip : ChipState  := {}
  eth  : BitVec 83  := 0#83
  deriving Repr

/-- Inputs the serializer sees in one cycle, from the chip state before the clock edge. -/
def ethTxNext (st : ChipState) (eth : BitVec 83) (uiIn : BitVec 8) : BitVec 83 :=
  let cfgMode   := BitVec.extractLsb' 7 1 uiIn == 1#1
  let cfgSclk   := BitVec.extractLsb' 6 1 uiIn == 1#1
  let cfgMosi   := BitVec.extractLsb' 5 1 uiIn
  let rising    := (cfgMode || st.streamEn) && cfgSclk && !st.cfgPrevClk
  let shifted : BitVec 32 := (BitVec.extractLsb' 0 31 st.cfgShift) ++ cfgMosi
  let wordDone  := rising && (st.cfgBitCnt == 31#5)
  let op        := BitVec.extractLsb' 28 4 shifted
  let commit    := cfgMode && wordDone
  ethTxStep eth (!cfgMode) (commit && op == 0x9#4) (BitVec.extractLsb' 0 18 shifted)
    (commit && op == 0x6#4) st.laneEn
    ((st.lane3.hostTxVld ++ st.lane2.hostTxVld) ++ (st.lane1.hostTxVld ++ st.lane0.hostTxVld))
    st.lane0.hostTx st.lane1.hostTx st.lane2.hostTx st.lane3.hostTx

/-- Advance the chip and its serializer by one rising clock edge. -/
def stepChipEth (S : ChipStateEth) (rstN : Bool) (uiIn uioIn : BitVec 8) : ChipStateEth :=
  { chip := stepChip S.chip rstN uiIn uioIn
    eth  := if !rstN then 0#83 else ethTxNext S.chip S.eth uiIn }

/-- Pins of the chip with the serializer: `chipOutputs` with the serializer's override applied to
    the lane output and output-enable vectors before the output crossbar. -/
def chipOutputsEth (S : ChipStateEth) (cfgMode : Bool) : ChipOutputs :=
  let st := S.chip
  let allOut : BitVec 16 := ethOverride S.eth
    (st.lane3.outPin ++ st.lane2.outPin ++ st.lane1.outPin ++ st.lane0.outPin) (ethTxPair S.eth)
  let allOe  : BitVec 16 := ethOverride S.eth
    (st.lane3.outOe ++ st.lane2.outOe ++ st.lane1.outOe ++ st.lane0.outOe) 3#2
  let physOut := route16Fast allOut st.outSel64
  let physOe  := route16Fast allOe  st.outSel64
  let rbByte :=
    if st.rbLane == 0#2 then st.lane0.hostTx
    else if st.rbLane == 1#2 then st.lane1.hostTx
    else if st.rbLane == 2#2 then st.lane2.hostTx
    else st.lane3.hostTx
  let rbCk :=
    if st.rbLane == 0#2 then st.ck0
    else if st.rbLane == 1#2 then st.ck1
    else if st.rbLane == 2#2 then st.ck2
    else st.ck3
  { uoOut  := if cfgMode then (if st.rbStatus then ckStatus rbCk st.bypass else rbByte)
              else BitVec.extractLsb' 0 8 physOut
  , uioOut := BitVec.extractLsb' 8 8 physOut
  , uioOe  := if cfgMode then 0#8 else BitVec.extractLsb' 8 8 physOe
  }

theorem stepChipEth_chip (S : ChipStateEth) (rstN : Bool) (ui uio : BitVec 8) :
    (stepChipEth S rstN ui uio).chip = stepChip S.chip rstN ui uio := rfl

/-- With the serializer idle, the pins are exactly those of the chip without it. -/
theorem chipOutputsEth_idle (S : ChipStateEth) (cfgMode : Bool) (h : ethTxActive S.eth = false) :
    chipOutputsEth S cfgMode = chipOutputs S.chip cfgMode := by
  simp only [chipOutputsEth, chipOutputs, ethOverride, h, Bool.false_eq_true, ↓reduceIte]

end Plumb.Spec
