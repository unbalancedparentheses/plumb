import LambdaHDL
import Plumb.RTL.System
import Plumb.RTL.EthTx

/-!
# `PlumbCore` with the 10BASE-T serializer (`plumbDesignEth`) — SPIKE

`plumbCoreMod` plus, appended at the end so every existing wire, register, submodule index and rule
keeps its position:

* register `eth_st` (83 bits, reset 0 = disabled);
* submodule `u_eth` (`PlumbEthTxStep`) fed by the lanes' registered `hostTx`/`hostTxVld`
  (bits 63..71 of each lane state), the lane enables, run mode, and SPI commands `0x9`/`0x6`;
* rule `rule_eth_step` (`eth_st := u_eth_next_state`, every cycle);
* `all_out` / `all_oe`: while the serializer is active, logical outputs 0/1 of lane `ovLane` are
  replaced by TX+/TX- and their enables by 1. The output crossbar is unchanged.

With `eth_st[0] = 0` (the reset value) the outputs are those of `plumbCoreMod`.
-/

namespace Plumb.RTL

open LambdaHDL HExpr
open Plumb.Spec

/-- Override logical outputs `{4·ovLane+1, 4·ovLane}` with `{~line, line}` while active. -/
def ethOverride (base : HExpr (.bv 16)) (st : HExpr (.bv 83)) (val2 : HExpr (.bv 2)) : HExpr (.bv 16) :=
  let ov   := bvSlice st 6 2
  let sh   := ov ++ litBV 0#2
  let mask := HExpr.bvShl (litBV 0x3#16) sh
  let ins  := HExpr.bvShl (HExpr.bvZext val2 16) sh
  HExpr.mux (ethTxActiveExpr st) ((base &&& ~~~mask) ||| ins) base

def plumbCoreEthMod : HModule :=
  let est  := bvRef 83 "eth_st"
  let l0   := bvRef 72 "lane0_st"
  let l1   := bvRef 72 "lane1_st"
  let l2   := bvRef 72 "lane2_st"
  let l3   := bvRef 72 "lane3_st"
  let line := ethTxLineExpr est
  let allOut := bvCat (bvCat (bvSlice l3 38 4) (bvSlice l2 38 4)) (bvCat (bvSlice l1 38 4) (bvSlice l0 38 4))
  let allOe  := bvCat (bvCat (bvSlice l3 42 4) (bvSlice l2 42 4)) (bvCat (bvSlice l1 42 4) (bvSlice l0 42 4))
  let wires := plumbCoreMod.wires.map fun w =>
    if w.name == "all_out" then { w with ty := .bv 16, expr := ethOverride allOut est (~~~line ++ line) }
    else if w.name == "all_oe" then { w with ty := .bv 16, expr := ethOverride allOe est (litBV 3#2) }
    else w
  let cfgOp := bvRef 4 "cfg_opcode"
  let ethSub : SubModInst :=
    { instName := "u_eth", moduleName := "PlumbEthTxStep"
      inWires  :=
        [ { portName := "state_in", ty := .bv 83, expr := est }
        , { portName := "run",      ty := .bit,   expr := ~~~(bitRef "cfg_mode") }
        , { portName := "cfg_wr",   ty := .bit,   expr := bitRef "cfg_commit" &&& (cfgOp === litBV 0x9#4) }
        , { portName := "cfg_data", ty := .bv 18, expr := bvSlice (bvRef 32 "cfg_next_w") 0 18 }
        , { portName := "soft_rst", ty := .bit,   expr := bitRef "soft_rst" }
        , { portName := "lane_en",  ty := .bv 4,  expr := bvRef 4 "lane_en" }
        , { portName := "vld",      ty := .bv 4,
            expr := bvCat (bvCat (bvSlice l3 71 1) (bvSlice l2 71 1)) (bvCat (bvSlice l1 71 1) (bvSlice l0 71 1)) }
        , { portName := "d0", ty := .bv 8, expr := bvSlice l0 63 8 }
        , { portName := "d1", ty := .bv 8, expr := bvSlice l1 63 8 }
        , { portName := "d2", ty := .bv 8, expr := bvSlice l2 63 8 }
        , { portName := "d3", ty := .bv 8, expr := bvSlice l3 63 8 } ]
      outPorts := [ { name := "next_state", ty := .bv 83 } ] }
  { plumbCoreMod with
    wires   := wires
    regs    := plumbCoreMod.regs ++ [ { name := "eth_st", ty := .bv 83, init := 0#83 } ]
    submods := plumbCoreMod.submods ++ [ethSub]
    rules   := plumbCoreMod.rules ++
      [ { name := "rule_eth_step", guard := .litBit true
          updates := [ .setReg "eth_st" (.bv 83) (bvRef 83 "u_eth_next_state") ] } ] }

/-- Whole design with the serializer. -/
def plumbDesignEth : HDesign :=
  { top     := "PlumbCore"
    modules :=
      [ plumbPinXbarMod
      , plumbEventXbarMod
      , plumbCodecStepMod
      , plumbRxFifoMod
      , plumbLaneStepMod
      , plumbEthTxStepMod
      , plumbCoreEthMod ] }

end Plumb.RTL
