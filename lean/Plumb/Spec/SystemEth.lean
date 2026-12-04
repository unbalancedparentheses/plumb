import Plumb.Spec.System
import Plumb.Spec.EthTx

/-!
# Chip model with the 10BASE-T serializer (`Plumb.Spec.SystemEth`) — SPIKE

The serializer is added *beside* `ChipState`, not inside it: its next state reads the current chip
state (lane `hostTx`/`hostTxVld`, lane enables, the SPI shift register) but nothing in `ChipState`
reads the serializer. So `(stepChipEth st …).chip = stepChip st.chip …` by definition
(`stepChipEth_chip`), and every existing theorem about `stepChip` (lane isolation, firmware,
boot-to-pins) transfers through that projection. Only the pin outputs change, and only while the
serializer is active (`chipOutputsEth_inactive`).
-/

namespace Plumb.Spec

structure ChipStateEth where
  chip : ChipState   := {}
  eth  : EthTxState  := {}
  deriving Repr

def stepChipEth (st : ChipStateEth) (rstN : Bool) (uiIn uioIn : BitVec 8) : ChipStateEth :=
  if !rstN then {} else
  let s := st.chip
  let cfgMode   := BitVec.extractLsb' 7 1 uiIn == 1#1
  let cfgSclk   := BitVec.extractLsb' 6 1 uiIn == 1#1
  let cfgMosi   := BitVec.extractLsb' 5 1 uiIn
  let spiActive := cfgMode || s.streamEn
  let rising    := spiActive && cfgSclk && !s.cfgPrevClk
  let shifted : BitVec 32 := (BitVec.extractLsb' 0 31 s.cfgShift) ++ cfgMosi
  let commit    := cfgMode && rising && (s.cfgBitCnt == 31#5)
  let op        := BitVec.extractLsb' 28 4 shifted
  let vld := s.lane3.hostTxVld ++ s.lane2.hostTxVld ++ s.lane1.hostTxVld ++ s.lane0.hostTxVld
  { chip := stepChip s rstN uiIn uioIn
    eth  := stepEthTx st.eth (!cfgMode) (commit && op == 0x9#4) (BitVec.extractLsb' 0 18 shifted)
              (commit && op == 0x6#4) s.laneEn vld
              s.lane0.hostTx s.lane1.hostTx s.lane2.hostTx s.lane3.hostTx }

/-- Replace logical outputs `{4·ovLane+1, 4·ovLane}` by `v` while the serializer is active. -/
def ethOverride16 (e : EthTxState) (base : BitVec 16) (v : BitVec 2) : BitVec 16 :=
  if ethTxActive e then
    let sh := (EthTx.ovLane e ++ 0#2).toNat
    let mask : BitVec 16 := 0x3#16 <<< sh
    (base &&& ~~~mask) ||| ((v.zeroExtend 16) <<< sh)
  else base

def chipOutputsEth (st : ChipStateEth) (cfgMode : Bool) : ChipOutputs :=
  let s := st.chip
  let line := ethTxLine st.eth
  let allOut0 : BitVec 16 := s.lane3.outPin ++ s.lane2.outPin ++ s.lane1.outPin ++ s.lane0.outPin
  let allOe0  : BitVec 16 := s.lane3.outOe  ++ s.lane2.outOe  ++ s.lane1.outOe  ++ s.lane0.outOe
  let allOut := ethOverride16 st.eth allOut0 (~~~line ++ line)
  let allOe  := ethOverride16 st.eth allOe0 3#2
  let physOut := route16Fast allOut s.outSel64
  let physOe  := route16Fast allOe  s.outSel64
  let rbByte :=
    if s.rbLane == 0#2 then s.lane0.hostTx
    else if s.rbLane == 1#2 then s.lane1.hostTx
    else if s.rbLane == 2#2 then s.lane2.hostTx
    else s.lane3.hostTx
  { uoOut  := if cfgMode then rbByte else BitVec.extractLsb' 0 8 physOut
  , uioOut := BitVec.extractLsb' 8 8 physOut
  , uioOe  := if cfgMode then 0#8 else BitVec.extractLsb' 8 8 physOe }

/-- The chip part of the extended model is exactly the existing chip model. -/
theorem stepChipEth_chip (st : ChipStateEth) (rstN : Bool) (ui uio : BitVec 8) :
    (stepChipEth st rstN ui uio).chip = stepChip st.chip rstN ui uio := by
  unfold stepChipEth; cases rstN <;> rfl

/-- While the serializer is not driving, the pins are exactly today's `chipOutputs`. -/
theorem chipOutputsEth_inactive (st : ChipStateEth) (cfgMode : Bool) (h : ethTxActive st.eth = false) :
    chipOutputsEth st cfgMode = chipOutputs st.chip cfgMode := by
  simp [chipOutputsEth, chipOutputs, ethOverride16, h]

end Plumb.Spec
