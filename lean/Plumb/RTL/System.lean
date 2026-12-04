import LambdaHDL
import Plumb.Spec.System
import Plumb.RTL.Crossbar
import Plumb.RTL.Codec
import Plumb.RTL.Lane
import Plumb.RTL.Fifo
import Plumb.RTL.EthTx
import Plumb.RTL.Verifier

/-!
# LambdaHDL Full-Chip 4-Lane ASIC Hierarchy (`Plumb.RTL.System`)

Generates the **ENTIRE** 4-lane `PlumbCore` ASIC inside `LambdaHDL` as a single
statically checked, true-hierarchy `HDesign`:
- 4 × `PlumbLaneStep` hierarchical instances (`u_lane0..3`)
- 4 × `64 × 16-bit` `MemKind.combLUT` instruction memories (`imem0..3`)
- 4 × `PlumbRxFifo` hierarchical 4-deep non-halting Host RX FIFOs (`u_fifo0..3`)
- 3 × `PlumbPinXbar` hierarchical instances (`u_in_xbar`, `u_out_xbar`, `u_oe_xbar`)
- 1 × `PlumbEventXbar` hierarchical instance (`u_evt_xbar`)
- 1 × `PlumbCodecStep` hierarchical instance (`u_codec_step`) + priority arbiter (`Lane 0 > 1 > 2 > 3`)
- 1 × `PlumbEthTxStep` 10BASE-T transmit serializer (`u_eth`, register `eth_st`) that overrides
  one lane's TX+/TX- outputs while a frame is on the wire (`Plumb.Spec.EthTx`)
- 1 × `PlumbVerifier` hierarchical instance (`u_verifier`): load-time program checker; a lane can
  only be enabled if its program passed (`Plumb.RTL.Verifier`)
- 32-bit SPI Host Configuration & Non-Halting Live Streaming Loader via Guarded Atomic Rules (`HRule`)
- Formal hardware safety assertion (`HAssert`: `cfg_mode => uio_oe == 0`)

Zero hand-written core SystemVerilog — only a thin 41-line Tiny Tapeout pin wrapper
(`tt_um_plumb.sv`) adapts `clk`/`rst_n`/`ena` to `PlumbCore`!
-/

namespace Plumb.RTL

open LambdaHDL HExpr
open Plumb.Spec

/-- Helper: select register `rd` from a lane's 72-bit packed state. -/
def laneRegExpr (st : HExpr (.bv 72)) (rd : HExpr (.bv 2)) : HExpr (.bv 8) :=
  mux4 rd (.bvSlice st 6 8) (.bvSlice st 14 8) (.bvSlice st 22 8) (.bvSlice st 30 8)

/-- Helper: update 4-bit nibble `idx` inside a 64-bit crossbar selector vector. -/
def setSel64Expr (sel64 : HExpr (.bv 64)) (idx val : HExpr (.bv 4)) : HExpr (.bv 64) :=
  let sh   := bvCat idx (litBV 0#2)
  let mask := HExpr.bvShl (litBV 0xF#64) sh
  let ins  := HExpr.bvShl (HExpr.bvZext val 64) sh
  (sel64 &&& ~~~mask) ||| ins

/-- Complete 4-lane Plumb ASIC core module (`PlumbCore`) in `LambdaHDL`. -/
def plumbCoreMod : HModule :=
  let uiIn   := bvRef 8 "ui_in"
  let uioIn  := bvRef 8 "uio_in"
  -- State registers
  let l0     := bvRef 72 "lane0_st"
  let l1     := bvRef 72 "lane1_st"
  let l2     := bvRef 72 "lane2_st"
  let l3     := bvRef 72 "lane3_st"
  let cst    := bvRef 80 "codec_st"
  let inSel  := bvRef 64 "in_sel64"
  let outSel := bvRef 64 "out_sel64"
  let laneEn := bvRef 4  "lane_en"
  let f0     := bvRef 39 "fifo0_st"
  let f1     := bvRef 39 "fifo1_st"
  let f2     := bvRef 39 "fifo2_st"
  let f3     := bvRef 39 "fifo3_st"
  let rbLane := bvRef 2  "rb_lane"
  let strmEn := bitRef   "stream_en"
  let cfgPrev := bitRef  "cfg_prev_clk"
  let cfgSh   := bvRef 31 "cfg_shift"
  let cfgCnt  := bvRef 5  "cfg_bit_cnt"
  let ethSt   := bvRef 83 "eth_st"
  let ck0     := bvRef 21 "ck0_st"
  let ck1     := bvRef 21 "ck1_st"
  let ck2     := bvRef 21 "ck2_st"
  let ck3     := bvRef 21 "ck3_st"
  let bypass  := bitRef   "bypass"
  let rbStat  := bitRef   "rb_status"

  -- Stage-1 combinational wires (depend only on inputs + registers, ready before combLUTs & submods)
  let cfgMode    := bitRef "cfg_mode"
  let cfgSclk    := bitRef "cfg_sclk"
  let cfgMosi    := bvRef 1 "cfg_mosi"
  let spiActive  := bitRef "spi_active"
  let cfgRising  := bitRef "cfg_rising"
  let cfgNextW   := bvRef 32 "cfg_next_w"
  let wordDone   := bitRef "word_done"
  let cfgCommit  := bitRef "cfg_commit"
  let pushCommit := bitRef "push_commit"
  let cfgOp      := bvRef 4 "cfg_opcode"
  let softRst    := bitRef "soft_rst"

  let en0 := bitRef "en0"
  let en1 := bitRef "en1"
  let en2 := bitRef "en2"
  let en3 := bitRef "en3"

  -- CombLUT instruction memory read outputs
  let inst0 := bvRef 16 "imem0_rdata"
  let inst1 := bvRef 16 "imem1_rdata"
  let inst2 := bvRef 16 "imem2_rdata"
  let inst3 := bvRef 16 "imem3_rdata"

  -- Codec priority arbitration expressions
  let creq0 := en0 &&& (.bvSlice l0 46 8 === .litBV 0#8) &&& (.bvSlice inst0 12 4 === .litBV Op.CODEC)
  let creq1 := en1 &&& (.bvSlice l1 46 8 === .litBV 0#8) &&& (.bvSlice inst1 12 4 === .litBV Op.CODEC)
  let creq2 := en2 &&& (.bvSlice l2 46 8 === .litBV 0#8) &&& (.bvSlice inst2 12 4 === .litBV Op.CODEC)
  let creq3 := en3 &&& (.bvSlice l3 46 8 === .litBV 0#8) &&& (.bvSlice inst3 12 4 === .litBV Op.CODEC)

  let cValid := creq0 ||| creq1 ||| creq2 ||| creq3
  let cCmd   := priorityMux
    [ (creq0, .bvSlice inst0 0 4)
    , (creq1, .bvSlice inst1 0 4)
    , (creq2, .bvSlice inst2 0 4) ] (.bvSlice inst3 0 4)
  let cData  := priorityMux
    [ (creq0, laneRegExpr l0 (.bvSlice inst0 10 2))
    , (creq1, laneRegExpr l1 (.bvSlice inst1 10 2))
    , (creq2, laneRegExpr l2 (.bvSlice inst2 10 2)) ] (laneRegExpr l3 (.bvSlice inst3 10 2))
  let cBit   := priorityMux
    [ (creq0, .bvSlice l0 62 1)
    , (creq1, .bvSlice l1 62 1)
    , (creq2, .bvSlice l2 62 1) ] (.bvSlice l3 62 1)

  -- HOST_RX FIFO pop detection (only active in run mode when lane is enabled & delay==0)
  let pop0 := en0 &&& (.bvSlice l0 46 8 === .litBV 0#8) &&& (.bvSlice inst0 12 4 === .litBV Op.HOST_IO) &&& (.bvSlice inst0 8 2 === .litBV 1#2)
  let pop1 := en1 &&& (.bvSlice l1 46 8 === .litBV 0#8) &&& (.bvSlice inst1 12 4 === .litBV Op.HOST_IO) &&& (.bvSlice inst1 8 2 === .litBV 1#2)
  let pop2 := en2 &&& (.bvSlice l2 46 8 === .litBV 0#8) &&& (.bvSlice inst2 12 4 === .litBV Op.HOST_IO) &&& (.bvSlice inst2 8 2 === .litBV 1#2)
  let pop3 := en3 &&& (.bvSlice l3 46 8 === .litBV 0#8) &&& (.bvSlice inst3 12 4 === .litBV Op.HOST_IO) &&& (.bvSlice inst3 8 2 === .litBV 1#2)

  let cfgPushLane := bvSlice cfgNextW 24 2
  let cfgPushData := bvSlice cfgNextW 0  8

  -- Submodule output references
  let routedIn  := bvRef 16 "u_in_xbar_out"
  let evtBus    := bvRef 4  "u_evt_xbar_out"
  let codecNext := bvRef 80 "u_codec_step_next_state"
  let codecResp := bvRef 18 "u_codec_step_resp"
  let f0Next    := bvRef 39 "u_fifo0_next_state"
  let f0Head    := bvRef 8  "u_fifo0_head"
  let f0Vld     := bvRef 1  "u_fifo0_valid"
  let f1Next    := bvRef 39 "u_fifo1_next_state"
  let f1Head    := bvRef 8  "u_fifo1_head"
  let f1Vld     := bvRef 1  "u_fifo1_valid"
  let f2Next    := bvRef 39 "u_fifo2_next_state"
  let f2Head    := bvRef 8  "u_fifo2_head"
  let f2Vld     := bvRef 1  "u_fifo2_valid"
  let f3Next    := bvRef 39 "u_fifo3_next_state"
  let f3Head    := bvRef 8  "u_fifo3_head"
  let f3Vld     := bvRef 1  "u_fifo3_valid"
  let l0Next    := bvRef 72 "u_lane0_next_state"
  let l1Next    := bvRef 72 "u_lane1_next_state"
  let l2Next    := bvRef 72 "u_lane2_next_state"
  let l3Next    := bvRef 72 "u_lane3_next_state"
  let physOut   := bvRef 16 "u_out_xbar_out"
  let physOe    := bvRef 16 "u_oe_xbar_out"
  let ckNext    := bvRef 21 "u_verifier_next_state"
  let ckAllowV  := bvRef 4  "u_verifier_allow"
  let ckStat    := bvRef 8  "u_verifier_status"

  -- Host SPI readback byte mux
  let rbByte := mux4 rbLane
    (bvSlice l0 63 8) (bvSlice l1 63 8) (bvSlice l2 63 8) (bvSlice l3 63 8)

  let uoOutExpr  := HExpr.mux cfgMode (HExpr.mux rbStat ckStat rbByte) (bvSlice physOut 0 8)
  let uioOutExpr := bvSlice physOut 8 8
  let uioOeExpr  := HExpr.mux cfgMode (litBV 0#8) (bvSlice physOe 8 8)

  let cfgImemLane := bvSlice cfgNextW 24 2
  let cfgImemWen  := cfgCommit &&& (cfgOp === litBV 0x1#4)

  { name    := "PlumbCore"
    inputs  := [ { name := "ui_in", ty := .bv 8 }, { name := "uio_in", ty := .bv 8 } ]
    wires   :=
      [ { name := "cfg_mode",    ty := .bit,   expr := .bvSlice uiIn 7 1 === .litBV 1#1 }
      , { name := "cfg_sclk",    ty := .bit,   expr := .bvSlice uiIn 6 1 === .litBV 1#1 }
      , { name := "cfg_mosi",    ty := .bv 1,  expr := .bvSlice uiIn 5 1 }
      , { name := "spi_active",  ty := .bit,   expr := cfgMode ||| strmEn }
      , { name := "cfg_rising",  ty := .bit,   expr := spiActive &&& cfgSclk &&& ~~~cfgPrev }
      , { name := "cfg_next_w",  ty := .bv 32, expr := cfgSh ++ cfgMosi }
      , { name := "word_done",   ty := .bit,   expr := cfgRising &&& (cfgCnt === .litBV 31#5) }
      , { name := "cfg_opcode",  ty := .bv 4,  expr := .bvSlice cfgNextW 28 4 }
      , { name := "cfg_commit",  ty := .bit,   expr := cfgMode &&& wordDone }
      , { name := "push_commit", ty := .bit,   expr := wordDone &&& (cfgOp === .litBV 0x5#4) }
      , { name := "soft_rst",    ty := .bit,   expr := cfgCommit &&& (cfgOp === .litBV 0x6#4) }
      , { name := "en0",         ty := .bit,   expr := ~~~cfgMode &&& (.bvSlice laneEn 0 1 === .litBV 1#1) }
      , { name := "en1",         ty := .bit,   expr := ~~~cfgMode &&& (.bvSlice laneEn 1 1 === .litBV 1#1) }
      , { name := "en2",         ty := .bit,   expr := ~~~cfgMode &&& (.bvSlice laneEn 2 1 === .litBV 1#1) }
      , { name := "en3",         ty := .bit,   expr := ~~~cfgMode &&& (.bvSlice laneEn 3 1 === .litBV 1#1) }
      , { name := "phys_in",     ty := .bv 16, expr := uioIn ++ uiIn }
      , { name := "all_out",     ty := .bv 16, expr := ethOverrideExpr ethSt (bvCat (bvCat (bvSlice l3 38 4) (bvSlice l2 38 4)) (bvCat (bvSlice l1 38 4) (bvSlice l0 38 4))) (ethTxPairExpr ethSt) }
      , { name := "all_oe",      ty := .bv 16, expr := ethOverrideExpr ethSt (bvCat (bvCat (bvSlice l3 42 4) (bvSlice l2 42 4)) (bvCat (bvSlice l1 42 4) (bvSlice l0 42 4))) (litBV 3#2) }
      ]
    regs    :=
      [ { name := "lane0_st",     ty := .bv 72, init := 0#72 }
      , { name := "lane1_st",     ty := .bv 72, init := 0#72 }
      , { name := "lane2_st",     ty := .bv 72, init := 0#72 }
      , { name := "lane3_st",     ty := .bv 72, init := 0#72 }
      , { name := "codec_st",     ty := .bv 80, init := initCodecBits }
      , { name := "in_sel64",     ty := .bv 64, init := identitySel64 }
      , { name := "out_sel64",    ty := .bv 64, init := identitySel64 }
      , { name := "lane_en",      ty := .bv 4,  init := 0#4 }
      , { name := "fifo0_st",     ty := .bv 39, init := 0#39 }
      , { name := "fifo1_st",     ty := .bv 39, init := 0#39 }
      , { name := "fifo2_st",     ty := .bv 39, init := 0#39 }
      , { name := "fifo3_st",     ty := .bv 39, init := 0#39 }
      , { name := "rb_lane",      ty := .bv 2,  init := 0#2 }
      , { name := "stream_en",    ty := .bit,   init := false }
      , { name := "cfg_prev_clk", ty := .bit,   init := false }
      , { name := "cfg_shift",    ty := .bv 31, init := 0#31 }
      , { name := "cfg_bit_cnt",  ty := .bv 5,  init := 0#5 }
      , { name := "eth_st",       ty := .bv 83, init := 0#83 }
      , { name := "ck0_st",       ty := .bv 21, init := 0#21 }
      , { name := "ck1_st",       ty := .bv 21, init := 0#21 }
      , { name := "ck2_st",       ty := .bv 21, init := 0#21 }
      , { name := "ck3_st",       ty := .bv 21, init := 0#21 }
      , { name := "bypass",       ty := .bit,   init := false }
      , { name := "rb_status",    ty := .bit,   init := false }
      ]
    mems    :=
      [ { name := "imem0", kind := .combLUT, addrWidth := 6, dataWidth := 16
          rAddr := .bvSlice l0 0 6, wEn := cfgImemWen &&& (cfgImemLane === .litBV 0#2)
          wAddr := .bvSlice cfgNextW 16 6, wData := .bvSlice cfgNextW 0 16 }
      , { name := "imem1", kind := .combLUT, addrWidth := 6, dataWidth := 16
          rAddr := .bvSlice l1 0 6, wEn := cfgImemWen &&& (cfgImemLane === .litBV 1#2)
          wAddr := .bvSlice cfgNextW 16 6, wData := .bvSlice cfgNextW 0 16 }
      , { name := "imem2", kind := .combLUT, addrWidth := 6, dataWidth := 16
          rAddr := .bvSlice l2 0 6, wEn := cfgImemWen &&& (cfgImemLane === .litBV 2#2)
          wAddr := .bvSlice cfgNextW 16 6, wData := .bvSlice cfgNextW 0 16 }
      , { name := "imem3", kind := .combLUT, addrWidth := 6, dataWidth := 16
          rAddr := .bvSlice l3 0 6, wEn := cfgImemWen &&& (cfgImemLane === .litBV 3#2)
          wAddr := .bvSlice cfgNextW 16 6, wData := .bvSlice cfgNextW 0 16 }
      ]
    submods :=
      [ { instName := "u_in_xbar", moduleName := "PlumbPinXbar"
          inWires  := [ { portName := "src", ty := .bv 16, expr := bvRef 16 "phys_in" }
                      , { portName := "sel64", ty := .bv 64, expr := inSel } ]
          outPorts := [ { name := "out", ty := .bv 16 } ] }
      , { instName := "u_evt_xbar", moduleName := "PlumbEventXbar"
          inWires  := [ { portName := "e0", ty := .bv 4, expr := .bvSlice l0 54 4 }
                      , { portName := "e1", ty := .bv 4, expr := .bvSlice l1 54 4 }
                      , { portName := "e2", ty := .bv 4, expr := .bvSlice l2 54 4 }
                      , { portName := "e3", ty := .bv 4, expr := .bvSlice l3 54 4 } ]
          outPorts := [ { name := "out", ty := .bv 4 } ] }
      , { instName := "u_codec_step", moduleName := "PlumbCodecStep"
          inWires  := [ { portName := "valid",    ty := .bit,   expr := cValid }
                      , { portName := "state_in", ty := .bv 80, expr := cst }
                      , { portName := "cmd",      ty := .bv 4,  expr := cCmd }
                      , { portName := "data_in",  ty := .bv 8,  expr := cData }
                      , { portName := "bit_in",   ty := .bv 1,  expr := cBit } ]
          outPorts := [ { name := "next_state", ty := .bv 80 }
                      , { name := "resp",       ty := .bv 18 } ] }
      , { instName := "u_fifo0", moduleName := "PlumbRxFifo"
          inWires  := [ { portName := "state_in",  ty := .bv 39, expr := f0 }
                      , { portName := "push",      ty := .bit,   expr := pushCommit &&& (cfgPushLane === .litBV 0#2) }
                      , { portName := "push_data", ty := .bv 8,  expr := cfgPushData }
                      , { portName := "pop",       ty := .bit,   expr := pop0 } ]
          outPorts := [ { name := "next_state", ty := .bv 39 }
                      , { name := "head",       ty := .bv 8  }
                      , { name := "valid",      ty := .bv 1  } ] }
      , { instName := "u_fifo1", moduleName := "PlumbRxFifo"
          inWires  := [ { portName := "state_in",  ty := .bv 39, expr := f1 }
                      , { portName := "push",      ty := .bit,   expr := pushCommit &&& (cfgPushLane === .litBV 1#2) }
                      , { portName := "push_data", ty := .bv 8,  expr := cfgPushData }
                      , { portName := "pop",       ty := .bit,   expr := pop1 } ]
          outPorts := [ { name := "next_state", ty := .bv 39 }
                      , { name := "head",       ty := .bv 8  }
                      , { name := "valid",      ty := .bv 1  } ] }
      , { instName := "u_fifo2", moduleName := "PlumbRxFifo"
          inWires  := [ { portName := "state_in",  ty := .bv 39, expr := f2 }
                      , { portName := "push",      ty := .bit,   expr := pushCommit &&& (cfgPushLane === .litBV 2#2) }
                      , { portName := "push_data", ty := .bv 8,  expr := cfgPushData }
                      , { portName := "pop",       ty := .bit,   expr := pop2 } ]
          outPorts := [ { name := "next_state", ty := .bv 39 }
                      , { name := "head",       ty := .bv 8  }
                      , { name := "valid",      ty := .bv 1  } ] }
      , { instName := "u_fifo3", moduleName := "PlumbRxFifo"
          inWires  := [ { portName := "state_in",  ty := .bv 39, expr := f3 }
                      , { portName := "push",      ty := .bit,   expr := pushCommit &&& (cfgPushLane === .litBV 3#2) }
                      , { portName := "push_data", ty := .bv 8,  expr := cfgPushData }
                      , { portName := "pop",       ty := .bit,   expr := pop3 } ]
          outPorts := [ { name := "next_state", ty := .bv 39 }
                      , { name := "head",       ty := .bv 8  }
                      , { name := "valid",      ty := .bv 1  } ] }
      , { instName := "u_lane0", moduleName := "PlumbLaneStep"
          inWires  := [ { portName := "en",          ty := .bit,   expr := en0 }
                      , { portName := "state_in",    ty := .bv 72, expr := l0 }
                      , { portName := "inst",        ty := .bv 16, expr := inst0 }
                      , { portName := "in_pin",      ty := .bv 4,  expr := .bvSlice routedIn 0 4 }
                      , { portName := "evt_in",      ty := .bv 4,  expr := evtBus }
                      , { portName := "host_rx",     ty := .bv 8,  expr := f0Head }
                      , { portName := "host_rx_vld", ty := .bv 1,  expr := f0Vld }
                      , { portName := "cresp_bits",  ty := .bv 18, expr := codecResp } ]
          outPorts := [ { name := "next_state", ty := .bv 72 } ] }
      , { instName := "u_lane1", moduleName := "PlumbLaneStep"
          inWires  := [ { portName := "en",          ty := .bit,   expr := en1 }
                      , { portName := "state_in",    ty := .bv 72, expr := l1 }
                      , { portName := "inst",        ty := .bv 16, expr := inst1 }
                      , { portName := "in_pin",      ty := .bv 4,  expr := .bvSlice routedIn 4 4 }
                      , { portName := "evt_in",      ty := .bv 4,  expr := evtBus }
                      , { portName := "host_rx",     ty := .bv 8,  expr := f1Head }
                      , { portName := "host_rx_vld", ty := .bv 1,  expr := f1Vld }
                      , { portName := "cresp_bits",  ty := .bv 18, expr := codecResp } ]
          outPorts := [ { name := "next_state", ty := .bv 72 } ] }
      , { instName := "u_lane2", moduleName := "PlumbLaneStep"
          inWires  := [ { portName := "en",          ty := .bit,   expr := en2 }
                      , { portName := "state_in",    ty := .bv 72, expr := l2 }
                      , { portName := "inst",        ty := .bv 16, expr := inst2 }
                      , { portName := "in_pin",      ty := .bv 4,  expr := .bvSlice routedIn 8 4 }
                      , { portName := "evt_in",      ty := .bv 4,  expr := evtBus }
                      , { portName := "host_rx",     ty := .bv 8,  expr := f2Head }
                      , { portName := "host_rx_vld", ty := .bv 1,  expr := f2Vld }
                      , { portName := "cresp_bits",  ty := .bv 18, expr := codecResp } ]
          outPorts := [ { name := "next_state", ty := .bv 72 } ] }
      , { instName := "u_lane3", moduleName := "PlumbLaneStep"
          inWires  := [ { portName := "en",          ty := .bit,   expr := en3 }
                      , { portName := "state_in",    ty := .bv 72, expr := l3 }
                      , { portName := "inst",        ty := .bv 16, expr := inst3 }
                      , { portName := "in_pin",      ty := .bv 4,  expr := .bvSlice routedIn 12 4 }
                      , { portName := "evt_in",      ty := .bv 4,  expr := evtBus }
                      , { portName := "host_rx",     ty := .bv 8,  expr := f3Head }
                      , { portName := "host_rx_vld", ty := .bv 1,  expr := f3Vld }
                      , { portName := "cresp_bits",  ty := .bv 18, expr := codecResp } ]
          outPorts := [ { name := "next_state", ty := .bv 72 } ] }
      , { instName := "u_out_xbar", moduleName := "PlumbPinXbar"
          inWires  := [ { portName := "src", ty := .bv 16, expr := bvRef 16 "all_out" }
                      , { portName := "sel64", ty := .bv 64, expr := outSel } ]
          outPorts := [ { name := "out", ty := .bv 16 } ] }
      , { instName := "u_oe_xbar", moduleName := "PlumbPinXbar"
          inWires  := [ { portName := "src", ty := .bv 16, expr := bvRef 16 "all_oe" }
                      , { portName := "sel64", ty := .bv 64, expr := outSel } ]
          outPorts := [ { name := "out", ty := .bv 16 } ] }
      , { instName := "u_eth", moduleName := "PlumbEthTxStep"
          inWires  := [ { portName := "state_in", ty := .bv 83, expr := ethSt }
                      , { portName := "run",      ty := .bit,   expr := ~~~cfgMode }
                      , { portName := "cfg_wr",   ty := .bit,   expr := cfgCommit &&& (cfgOp === .litBV 0x9#4) }
                      , { portName := "cfg_data", ty := .bv 18, expr := .bvSlice cfgNextW 0 18 }
                      , { portName := "soft_rst", ty := .bit,   expr := softRst }
                      , { portName := "lane_en",  ty := .bv 4,  expr := laneEn }
                      , { portName := "vld",      ty := .bv 4,  expr := bvCat (bvCat (bvSlice l3 71 1) (bvSlice l2 71 1)) (bvCat (bvSlice l1 71 1) (bvSlice l0 71 1)) }
                      , { portName := "d0",       ty := .bv 8,  expr := .bvSlice l0 63 8 }
                      , { portName := "d1",       ty := .bv 8,  expr := .bvSlice l1 63 8 }
                      , { portName := "d2",       ty := .bv 8,  expr := .bvSlice l2 63 8 }
                      , { portName := "d3",       ty := .bv 8,  expr := .bvSlice l3 63 8 } ]
          outPorts := [ { name := "next_state", ty := .bv 83 } ] }
      , { instName := "u_verifier", moduleName := "PlumbVerifier"
          inWires  := [ { portName := "ck0",    ty := .bv 21, expr := ck0 }
                      , { portName := "ck1",    ty := .bv 21, expr := ck1 }
                      , { portName := "ck2",    ty := .bv 21, expr := ck2 }
                      , { portName := "ck3",    ty := .bv 21, expr := ck3 }
                      , { portName := "pc0",    ty := .bv 6,  expr := .bvSlice l0 0 6 }
                      , { portName := "pc1",    ty := .bv 6,  expr := .bvSlice l1 0 6 }
                      , { portName := "pc2",    ty := .bv 6,  expr := .bvSlice l2 0 6 }
                      , { portName := "pc3",    ty := .bv 6,  expr := .bvSlice l3 0 6 }
                      , { portName := "bypass", ty := .bit,   expr := bypass }
                      , { portName := "wlane",  ty := .bv 2,  expr := cfgImemLane }
                      , { portName := "waddr",  ty := .bv 6,  expr := .bvSlice cfgNextW 16 6 }
                      , { portName := "wword",  ty := .bv 16, expr := .bvSlice cfgNextW 0 16 }
                      , { portName := "rblane", ty := .bv 2,  expr := rbLane } ]
          outPorts := [ { name := "next_state", ty := .bv 21 }
                      , { name := "allow",      ty := .bv 4  }
                      , { name := "status",     ty := .bv 8  } ] }
      ]
    rules   :=
      [ { name    := "rule_fifo_step"
          guard   := .litBit true
          updates :=
            [ .setReg "fifo0_st" (.bv 39) f0Next
            , .setReg "fifo1_st" (.bv 39) f1Next
            , .setReg "fifo2_st" (.bv 39) f2Next
            , .setReg "fifo3_st" (.bv 39) f3Next ] }
      , { name    := "rule_spi_sclk_track"
          guard   := spiActive
          updates := [ .setReg "cfg_prev_clk" .bit cfgSclk ] }
      , { name    := "rule_spi_idle_clear"
          guard   := ~~~spiActive
          updates :=
            [ .setReg "cfg_prev_clk" .bit     (.litBit false)
            , .setReg "cfg_shift"    (.bv 31) (.litBV 0#31)
            , .setReg "cfg_bit_cnt"  (.bv 5)  (.litBV 0#5) ] }
      , { name    := "rule_cfg_shift"
          guard   := cfgRising &&& ~~~(cfgCnt === .litBV 31#5)
          updates :=
            [ .setReg "cfg_shift"   (.bv 31) (.bvSlice cfgNextW 0 31)
            , .setReg "cfg_bit_cnt" (.bv 5)  (cfgCnt + .litBV 1#5) ] }
      , { name    := "rule_word_done_clear"
          guard   := wordDone
          updates :=
            [ .setReg "cfg_shift"   (.bv 31) (.litBV 0#31)
            , .setReg "cfg_bit_cnt" (.bv 5)  (.litBV 0#5) ] }
      , { name    := "rule_cfg_lane_en"
          guard   := cfgCommit &&& (cfgOp === .litBV 0x2#4)
          updates := [ .setReg "lane_en" (.bv 4) (.bvSlice cfgNextW 0 4 &&& ckAllowV) ] }
      , { name    := "rule_cfg_imem_check"
          guard   := cfgImemWen
          updates :=
            [ .setReg "ck0_st" (.bv 21) (HExpr.mux (cfgImemLane === .litBV 0#2) ckNext ck0)
            , .setReg "ck1_st" (.bv 21) (HExpr.mux (cfgImemLane === .litBV 1#2) ckNext ck1)
            , .setReg "ck2_st" (.bv 21) (HExpr.mux (cfgImemLane === .litBV 2#2) ckNext ck2)
            , .setReg "ck3_st" (.bv 21) (HExpr.mux (cfgImemLane === .litBV 3#2) ckNext ck3)
            , .setReg "lane_en" (.bv 4)
                (laneEn &&& ~~~(mux4 cfgImemLane (litBV 1#4) (litBV 2#4) (litBV 4#4) (litBV 8#4))) ] }
      , { name    := "rule_cfg_bypass"
          guard   := cfgCommit &&& (cfgOp === .litBV 0xA#4)
          updates := [ .setReg "bypass" .bit (bypass ||| (.bvSlice cfgNextW 0 1 === .litBV 1#1)) ] }
      , { name    := "rule_cfg_out_xbar"
          guard   := cfgCommit &&& (cfgOp === .litBV 0x3#4)
          updates := [ .setReg "out_sel64" (.bv 64) (setSel64Expr outSel (.bvSlice cfgNextW 16 4) (.bvSlice cfgNextW 0 4)) ] }
      , { name    := "rule_cfg_in_xbar"
          guard   := cfgCommit &&& (cfgOp === .litBV 0x4#4)
          updates := [ .setReg "in_sel64" (.bv 64) (setSel64Expr inSel (.bvSlice cfgNextW 16 4) (.bvSlice cfgNextW 0 4)) ] }
      , { name    := "rule_cfg_soft_rst"
          guard   := softRst
          updates :=
            [ .setReg "lane0_st" (.bv 72) (.litBV 0#72)
            , .setReg "lane1_st" (.bv 72) (.litBV 0#72)
            , .setReg "lane2_st" (.bv 72) (.litBV 0#72)
            , .setReg "lane3_st" (.bv 72) (.litBV 0#72)
            , .setReg "codec_st" (.bv 80) (.litBV initCodecBits) ] }
      , { name    := "rule_cfg_rb_lane"
          guard   := cfgCommit &&& (cfgOp === .litBV 0x7#4)
          updates :=
            [ .setReg "rb_lane" (.bv 2) (.bvSlice cfgNextW 0 2)
            , .setReg "rb_status" .bit (.bvSlice cfgNextW 2 1 === .litBV 1#1) ] }
      , { name    := "rule_cfg_stream_en"
          guard   := cfgCommit &&& (cfgOp === .litBV 0x8#4)
          updates := [ .setReg "stream_en" .bit (.bvSlice cfgNextW 0 1 === .litBV 1#1) ] }
      , { name    := "rule_run_mode"
          guard   := ~~~cfgMode
          updates :=
            [ .setReg "lane0_st" (.bv 72) l0Next
            , .setReg "lane1_st" (.bv 72) l1Next
            , .setReg "lane2_st" (.bv 72) l2Next
            , .setReg "lane3_st" (.bv 72) l3Next
            , .setReg "codec_st" (.bv 80) codecNext ] }
      , { name    := "rule_eth_step"
          guard   := .litBit true
          updates := [ .setReg "eth_st" (.bv 83) (bvRef 83 "u_eth_next_state") ] }
      ]
    outputs :=
      [ { name := "uo_out",  ty := .bv 8, expr := uoOutExpr }
      , { name := "uio_out", ty := .bv 8, expr := uioOutExpr }
      , { name := "uio_oe",  ty := .bv 8, expr := uioOeExpr } ]
    asserts :=
      [ { name := "cfg_mode_hiz"
          cond := ~~~cfgMode ||| (uioOeExpr === .litBV 0#8)
          msg  := "Bidirectional pads must be Hi-Z (uio_oe == 0) in configuration mode!" } ] }

/-- Complete hierarchical `LambdaHDL` design for the entire 4-lane Plumb ASIC! -/
def plumbDesign : HDesign :=
  { top     := "PlumbCore"
    modules :=
      [ plumbPinXbarMod
      , plumbEventXbarMod
      , plumbCodecStepMod
      , plumbRxFifoMod
      , plumbLaneStepMod
      , plumbEthTxStepMod
      , plumbVerifierMod
      , plumbCoreMod ] }

end Plumb.RTL
