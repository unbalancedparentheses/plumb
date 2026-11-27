import Plumb.Spec.ISA
import Plumb.Spec.Codec
import Plumb.Spec.Crossbar
import Plumb.Spec.Fifo

/-!
# Plumb Full-Chip Executable Golden Model (`Plumb.Spec.System`)

Models the entire `tt_um_plumb` ASIC cycle-for-cycle:
- 4 protocol lanes with 64 × 16-bit instruction memory each
- Pin crossbar (`inSel64`, `outSel64`, identity default on reset)
- Shared 32-bit CRC / LFSR / line-codec engine (priority arbitration: lane 0 > 1 > 2 > 3)
- Inter-lane event crossbar
- 4 × 4-deep non-halting circular Host RX FIFOs (`fifo0..3`)
- 32-bit SPI host configuration & live streaming loader (`cfg_mode = ui_in[7]`,
  `cfg_sclk = ui_in[6]`, `cfg_mosi = ui_in[5]`, `stream_en` via cmd `0x8`)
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
  lane0      : LaneState   := {}
  lane1      : LaneState   := {}
  lane2      : LaneState   := {}
  lane3      : LaneState   := {}
  imem0      : IMem        := emptyIMem
  imem1      : IMem        := emptyIMem
  imem2      : IMem        := emptyIMem
  imem3      : IMem        := emptyIMem
  codec      : CodecState  := {}
  inSel64    : BitVec 64   := identitySel64
  outSel64   : BitVec 64   := identitySel64
  laneEn     : BitVec 4    := 0#4
  fifo0      : RxFifoState := {}
  fifo1      : RxFifoState := {}
  fifo2      : RxFifoState := {}
  fifo3      : RxFifoState := {}
  rbLane     : BitVec 2    := 0#2
  streamEn   : Bool        := false
  -- SPI host configuration / live streaming loader state
  cfgPrevClk : Bool        := false
  cfgShift   : BitVec 32   := 0#32
  cfgBitCnt  : BitVec 5    := 0#5
  deriving Repr

/-- Chip outputs matching Tiny Tapeout `tt_um_plumb` ports. -/
structure ChipOutputs where
  uoOut  : BitVec 8
  uioOut : BitVec 8
  uioOe  : BitVec 8
  deriving Repr, BEq, DecidableEq

/-- Fast pin routing helper: skips 16× bit extraction when crossbar is at reset identity
    (proven equal to `route16` by `Plumb.Proofs.route16_identity`). -/
@[inline] def route16Fast (src : BitVec 16) (sel64 : BitVec 64) : BitVec 16 :=
  if sel64 == identitySel64 then src else route16 src sel64

/-- Compute combinational outputs of `tt_um_plumb` from current chip state and `cfg_mode`. -/
def chipOutputs (st : ChipState) (cfgMode : Bool) : ChipOutputs :=
  let allOut : BitVec 16 := st.lane3.outPin ++ st.lane2.outPin ++ st.lane1.outPin ++ st.lane0.outPin
  let allOe  : BitVec 16 := st.lane3.outOe  ++ st.lane2.outOe  ++ st.lane1.outOe  ++ st.lane0.outOe
  let physOut := route16Fast allOut st.outSel64
  let physOe  := route16Fast allOe  st.outSel64
  let rbByte :=
    if st.rbLane == 0#2 then st.lane0.hostTx
    else if st.rbLane == 1#2 then st.lane1.hostTx
    else if st.rbLane == 2#2 then st.lane2.hostTx
    else st.lane3.hostTx
  { uoOut  := if cfgMode then rbByte else BitVec.extractLsb' 0 8 physOut
  , uioOut := BitVec.extractLsb' 8 8 physOut
  , uioOe  := if cfgMode then 0#8 else BitVec.extractLsb' 8 8 physOe
  }

/-- Apply a completed 32-bit SPI host configuration command word (excluding `0x5` handled by FIFOs). -/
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
  else if cmd == 0x6#4 then
    { st with
      lane0 := {}, lane1 := {}, lane2 := {}, lane3 := {}
      codec := {}
    }
  else if cmd == 0x7#4 then
    { st with rbLane := BitVec.extractLsb' 0 2 w }
  else if cmd == 0x8#4 then
    { st with streamEn := BitVec.extractLsb' 0 1 w == 1#1 }
  else
    st

/-- Advance the entire `tt_um_plumb` chip by 1 rising clock edge. -/
def stepChip (st : ChipState) (rstN : Bool) (uiIn uioIn : BitVec 8) : ChipState :=
  if !rstN then
    {}
  else
    let cfgMode   := BitVec.extractLsb' 7 1 uiIn == 1#1
    let cfgSclk   := BitVec.extractLsb' 6 1 uiIn == 1#1
    let cfgMosi   := BitVec.extractLsb' 5 1 uiIn
    let spiActive := cfgMode || st.streamEn
    let rising    := spiActive && cfgSclk && !st.cfgPrevClk
    let shifted : BitVec 32 := (BitVec.extractLsb' 0 31 st.cfgShift) ++ cfgMosi
    let wordDone  := rising && (st.cfgBitCnt == 31#5)
    let cmdOp     := BitVec.extractLsb' 28 4 shifted
    let pushLane  := BitVec.extractLsb' 24 2 shifted
    let pushData  := BitVec.extractLsb' 0  8 shifted
    let pushCommit := wordDone && (cmdOp == 0x5#4)

    let nextCfgPrev := if spiActive then cfgSclk else false
    let nextCfgShift :=
      if !spiActive then 0#32
      else if rising then (if st.cfgBitCnt == 31#5 then 0#32 else shifted)
      else st.cfgShift
    let nextCfgCnt :=
      if !spiActive then 0#5
      else if rising then (if st.cfgBitCnt == 31#5 then 0#5 else st.cfgBitCnt + 1#5)
      else st.cfgBitCnt

    if cfgMode then
      let st1 := if wordDone then applyHostCmd st shifted else st
      { st1 with
        fifo0      := stepRxFifo st.fifo0 (pushCommit && (pushLane == 0#2)) pushData false
        fifo1      := stepRxFifo st.fifo1 (pushCommit && (pushLane == 1#2)) pushData false
        fifo2      := stepRxFifo st.fifo2 (pushCommit && (pushLane == 2#2)) pushData false
        fifo3      := stepRxFifo st.fifo3 (pushCommit && (pushLane == 3#2)) pushData false
        cfgPrevClk := nextCfgPrev
        cfgShift   := nextCfgShift
        cfgBitCnt  := nextCfgCnt
      }
    else
      let physIn : BitVec 16 := uioIn ++ uiIn
      let routedIn := route16Fast physIn st.inSel64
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

      let lane0' := stepLane en0 st.lane0 inst0 in0 evtBus (rxFifoHead st.fifo0) (rxFifoValid st.fifo0) codecResp
      let lane1' := stepLane en1 st.lane1 inst1 in1 evtBus (rxFifoHead st.fifo1) (rxFifoValid st.fifo1) codecResp
      let lane2' := stepLane en2 st.lane2 inst2 in2 evtBus (rxFifoHead st.fifo2) (rxFifoValid st.fifo2) codecResp
      let lane3' := stepLane en3 st.lane3 inst3 in3 evtBus (rxFifoHead st.fifo3) (rxFifoValid st.fifo3) codecResp

      -- Pop FIFO if lane executed HOST_IO sub=1 (`HOST_RX`)
      let pop0 := en0 && (st.lane0.delay == 0#8) && (BitVec.extractLsb' 12 4 inst0 == Op.HOST_IO) && (BitVec.extractLsb' 8 2 inst0 == 1#2)
      let pop1 := en1 && (st.lane1.delay == 0#8) && (BitVec.extractLsb' 12 4 inst1 == Op.HOST_IO) && (BitVec.extractLsb' 8 2 inst1 == 1#2)
      let pop2 := en2 && (st.lane2.delay == 0#8) && (BitVec.extractLsb' 12 4 inst2 == Op.HOST_IO) && (BitVec.extractLsb' 8 2 inst2 == 1#2)
      let pop3 := en3 && (st.lane3.delay == 0#8) && (BitVec.extractLsb' 12 4 inst3 == Op.HOST_IO) && (BitVec.extractLsb' 8 2 inst3 == 1#2)

      { st with
        lane0      := lane0'
        lane1      := lane1'
        lane2      := lane2'
        lane3      := lane3'
        codec      := nextCodec
        fifo0      := stepRxFifo st.fifo0 (pushCommit && (pushLane == 0#2)) pushData pop0
        fifo1      := stepRxFifo st.fifo1 (pushCommit && (pushLane == 1#2)) pushData pop1
        fifo2      := stepRxFifo st.fifo2 (pushCommit && (pushLane == 2#2)) pushData pop2
        fifo3      := stepRxFifo st.fifo3 (pushCommit && (pushLane == 3#2)) pushData pop3
        cfgPrevClk := nextCfgPrev
        cfgShift   := nextCfgShift
        cfgBitCnt  := nextCfgCnt
      }

end Plumb.Spec
