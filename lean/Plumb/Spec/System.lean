import Plumb.Spec.ISA
import Plumb.Spec.Codec
import Plumb.Spec.Crossbar

/-!
# Plumb Full-Chip Executable Golden Model (`Plumb.Spec.System`)

Models the entire `tt_um_plumb` ASIC cycle-for-cycle:
- 4 protocol lanes with 64 × 16-bit instruction memory each
- Pin crossbar (`inSel64`, `outSel64`, identity default on reset)
- Shared CRC / LFSR / line-codec engine (priority arbitration: lane 0 > 1 > 2 > 3)
- Inter-lane event crossbar
- 32-bit SPI host configuration loader (`cfg_mode = ui_in[7]`, `cfg_sclk = ui_in[6]`, `cfg_mosi = ui_in[5]`)
-/

namespace Plumb.Spec

/-- 64 × 16-bit instruction memory for a single lane. -/
abbrev IMem := Array (BitVec 16)

def emptyIMem : IMem := Array.replicate 64 0#16

def readIMem (m : IMem) (pc : BitVec 6) : BitVec 16 :=
  m.getD pc.toNat 0#16

def writeIMem (m : IMem) (addr : BitVec 6) (inst : BitVec 16) : IMem :=
  if h : addr.toNat < m.size then m.set addr.toNat inst h else m

/-- Full chip state of `tt_um_plumb`. -/
structure ChipState where
  lane0      : LaneState := {}
  lane1      : LaneState := {}
  lane2      : LaneState := {}
  lane3      : LaneState := {}
  imem0      : IMem := emptyIMem
  imem1      : IMem := emptyIMem
  imem2      : IMem := emptyIMem
  imem3      : IMem := emptyIMem
  codec      : CodecState := {}
  inSel64    : BitVec 64 := identitySel64
  outSel64   : BitVec 64 := identitySel64
  laneEn     : BitVec 4  := 0#4
  hostRx0    : BitVec 8  := 0#8
  hostRx1    : BitVec 8  := 0#8
  hostRx2    : BitVec 8  := 0#8
  hostRx3    : BitVec 8  := 0#8
  hostRxVld  : BitVec 4  := 0#4
  rbLane     : BitVec 2  := 0#2
  -- SPI host configuration loader state
  cfgPrevClk : Bool      := false
  cfgShift   : BitVec 32 := 0#32
  cfgBitCnt  : BitVec 5  := 0#5
  deriving Repr

/-- Chip outputs matching Tiny Tapeout `tt_um_plumb` ports. -/
structure ChipOutputs where
  uoOut  : BitVec 8
  uioOut : BitVec 8
  uioOe  : BitVec 8
  deriving Repr, BEq, DecidableEq

/-- Compute combinational outputs of `tt_um_plumb` from current chip state and `cfg_mode`. -/
def chipOutputs (st : ChipState) (cfgMode : Bool) : ChipOutputs :=
  let allOut : BitVec 16 := st.lane3.outPin ++ st.lane2.outPin ++ st.lane1.outPin ++ st.lane0.outPin
  let allOe  : BitVec 16 := st.lane3.outOe  ++ st.lane2.outOe  ++ st.lane1.outOe  ++ st.lane0.outOe
  let physOut := route16 allOut st.outSel64
  let physOe  := route16 allOe  st.outSel64
  let rbByte :=
    if st.rbLane == 0#2 then st.lane0.hostTx
    else if st.rbLane == 1#2 then st.lane1.hostTx
    else if st.rbLane == 2#2 then st.lane2.hostTx
    else st.lane3.hostTx
  { uoOut  := if cfgMode then rbByte else BitVec.extractLsb' 0 8 physOut
  , uioOut := BitVec.extractLsb' 8 8 physOut
  , uioOe  := if cfgMode then 0#8 else BitVec.extractLsb' 8 8 physOe
  }

/-- Apply a completed 32-bit SPI host configuration command word. -/
def applyHostCmd (st : ChipState) (w : BitVec 32) : ChipState :=
  let cmd := BitVec.extractLsb' 28 4 w
  if cmd == 0x1#4 then
    let lane := BitVec.extractLsb' 24 2 w
    let addr := BitVec.extractLsb' 16 6 w
    let inst := BitVec.extractLsb' 0  16 w
    { st with
      imem0 := if lane == 0#2 then writeIMem st.imem0 addr inst else st.imem0
      imem1 := if lane == 1#2 then writeIMem st.imem1 addr inst else st.imem1
      imem2 := if lane == 2#2 then writeIMem st.imem2 addr inst else st.imem2
      imem3 := if lane == 3#2 then writeIMem st.imem3 addr inst else st.imem3
    }
  else if cmd == 0x2#4 then
    { st with laneEn := BitVec.extractLsb' 0 4 w }
  else if cmd == 0x3#4 then
    let physOut := BitVec.extractLsb' 16 4 w
    let logSrc  := BitVec.extractLsb' 0  4 w
    { st with outSel64 := setSel64 st.outSel64 physOut logSrc }
  else if cmd == 0x4#4 then
    let logIn   := BitVec.extractLsb' 16 4 w
    let physSrc := BitVec.extractLsb' 0  4 w
    { st with inSel64 := setSel64 st.inSel64 logIn physSrc }
  else if cmd == 0x5#4 then
    let lane := BitVec.extractLsb' 24 2 w
    let data := BitVec.extractLsb' 0  8 w
    let vld  := setBit4 st.hostRxVld lane 1#1
    { st with
      hostRx0 := if lane == 0#2 then data else st.hostRx0
      hostRx1 := if lane == 1#2 then data else st.hostRx1
      hostRx2 := if lane == 2#2 then data else st.hostRx2
      hostRx3 := if lane == 3#2 then data else st.hostRx3
      hostRxVld := vld
    }
  else if cmd == 0x6#4 then
    { st with
      lane0 := {}, lane1 := {}, lane2 := {}, lane3 := {}
      codec := {}
    }
  else if cmd == 0x7#4 then
    { st with rbLane := BitVec.extractLsb' 0 2 w }
  else
    st

/-- Advance the entire `tt_um_plumb` chip by 1 rising clock edge. -/
def stepChip (st : ChipState) (rstN : Bool) (uiIn uioIn : BitVec 8) : ChipState :=
  if !rstN then
    {}
  else
    let cfgMode := BitVec.extractLsb' 7 1 uiIn == 1#1
    let cfgSclk := BitVec.extractLsb' 6 1 uiIn == 1#1
    let cfgMosi := BitVec.extractLsb' 5 1 uiIn
    if cfgMode then
      let rising := cfgSclk && !st.cfgPrevClk
      if rising then
        let shifted : BitVec 32 := (BitVec.extractLsb' 0 31 st.cfgShift) ++ cfgMosi
        if st.cfgBitCnt == 31#5 then
          let st' := applyHostCmd st shifted
          { st' with cfgPrevClk := cfgSclk, cfgShift := 0#32, cfgBitCnt := 0#5 }
        else
          { st with cfgPrevClk := cfgSclk, cfgShift := shifted, cfgBitCnt := st.cfgBitCnt + 1#5 }
      else
        { st with cfgPrevClk := cfgSclk }
    else
      -- Reset SPI bit counter while in run mode
      let physIn : BitVec 16 := uioIn ++ uiIn
      let routedIn := route16 physIn st.inSel64
      let in0 := BitVec.extractLsb' 0  4 routedIn
      let in1 := BitVec.extractLsb' 4  4 routedIn
      let in2 := BitVec.extractLsb' 8  4 routedIn
      let in3 := BitVec.extractLsb' 12 4 routedIn
      let evtBus := eventXbar st.lane0.evtOut st.lane1.evtOut st.lane2.evtOut st.lane3.evtOut

      let en0 := BitVec.extractLsb' 0 1 st.laneEn == 1#1
      let en1 := BitVec.extractLsb' 1 1 st.laneEn == 1#1
      let en2 := BitVec.extractLsb' 2 1 st.laneEn == 1#1
      let en3 := BitVec.extractLsb' 3 1 st.laneEn == 1#1

      let inst0 := readIMem st.imem0 st.lane0.pc
      let inst1 := readIMem st.imem1 st.lane1.pc
      let inst2 := readIMem st.imem2 st.lane2.pc
      let inst3 := readIMem st.imem3 st.lane3.pc

      -- Shared codec priority arbitration (lane 0 > 1 > 2 > 3)
      let (v0, c0, d0, b0) := laneCodecReq en0 st.lane0 inst0
      let (v1, c1, d1, b1) := laneCodecReq en1 st.lane1 inst1
      let (v2, c2, d2, b2) := laneCodecReq en2 st.lane2 inst2
      let (v3, c3, d3, b3) := laneCodecReq en3 st.lane3 inst3

      let codecValid := v0 || v1 || v2 || v3
      let codecCmd   := if v0 then c0 else if v1 then c1 else if v2 then c2 else c3
      let codecData  := if v0 then d0 else if v1 then d1 else if v2 then d2 else d3
      let codecBit   := if v0 then b0 else if v1 then b1 else if v2 then b2 else b3

      let (nextCodec, codecResp) := stepCodec codecValid st.codec codecCmd codecData codecBit

      let lane0' := stepLane en0 st.lane0 inst0 in0 evtBus st.hostRx0 (BitVec.extractLsb' 0 1 st.hostRxVld) codecResp
      let lane1' := stepLane en1 st.lane1 inst1 in1 evtBus st.hostRx1 (BitVec.extractLsb' 1 1 st.hostRxVld) codecResp
      let lane2' := stepLane en2 st.lane2 inst2 in2 evtBus st.hostRx2 (BitVec.extractLsb' 2 1 st.hostRxVld) codecResp
      let lane3' := stepLane en3 st.lane3 inst3 in3 evtBus st.hostRx3 (BitVec.extractLsb' 3 1 st.hostRxVld) codecResp

      -- Clear hostRxVld bit if lane executed HOST_IO sub=1 (pop)
      let pop0 := en0 && (st.lane0.delay == 0#8) && (BitVec.extractLsb' 12 4 inst0 == Op.HOST_IO) && (BitVec.extractLsb' 8 2 inst0 == 1#2)
      let pop1 := en1 && (st.lane1.delay == 0#8) && (BitVec.extractLsb' 12 4 inst1 == Op.HOST_IO) && (BitVec.extractLsb' 8 2 inst1 == 1#2)
      let pop2 := en2 && (st.lane2.delay == 0#8) && (BitVec.extractLsb' 12 4 inst2 == Op.HOST_IO) && (BitVec.extractLsb' 8 2 inst2 == 1#2)
      let pop3 := en3 && (st.lane3.delay == 0#8) && (BitVec.extractLsb' 12 4 inst3 == Op.HOST_IO) && (BitVec.extractLsb' 8 2 inst3 == 1#2)
      let clearMask : BitVec 4 :=
        (if pop3 then 0#1 else 1#1) ++ (if pop2 then 0#1 else 1#1) ++
        (if pop1 then 0#1 else 1#1) ++ (if pop0 then 0#1 else 1#1)

      { st with
        lane0      := lane0'
        lane1      := lane1'
        lane2      := lane2'
        lane3      := lane3'
        codec      := nextCodec
        hostRxVld  := st.hostRxVld &&& clearMask
        cfgPrevClk := false
        cfgShift   := 0#32
        cfgBitCnt  := 0#5
      }

end Plumb.Spec
