import LambdaHDL
import Plumb.RTL.System
import Plumb.RTL.SystemEth

/-!
# LambdaHDL RTL & FIRRTL Code Generator CLI (`Plumb.EmitMain`)

Statically verifies `plumbDesign` via `LambdaHDL.Check.checkDesign` and emits:
- `rtl/gen/plumb_design.sv`     — Full hierarchical 4-lane SystemVerilog ASIC (`PlumbCore`)
- `rtl/gen/plumb_design.fir`    — Industrial FIRRTL 4.0.0 for CIRCT `firtool`
- `rtl/gen/plumb_pin_xbar.sv`   — Standalone `PlumbPinXbar` (Yosys SAT)
- `rtl/gen/plumb_event_xbar.sv` — Standalone `PlumbEventXbar` (Yosys SAT)
- `rtl/gen/plumb_codec_step.sv` — Standalone `PlumbCodecStep` (Yosys SAT)
- `rtl/gen/plumb_lane_step.sv`  — Standalone `PlumbLaneStep` (Yosys SAT)
- `rtl/gen/plumb_codec.sv`      — Standalone sequential `PlumbCodec` (Yosys sequential SAT)
- `rtl/gen/plumb_lane.sv`       — Standalone sequential `PlumbLane` (Yosys sequential SAT)
-/

open LambdaHDL
open Plumb.RTL

def main : IO Unit := do
  -- SPIKE: `PLUMB_ETH=1` emits the variant with the 10BASE-T serializer (`plumbDesignEth`).
  let eth := (← IO.getEnv "PLUMB_ETH") == some "1"
  let plumbDesign := if eth then plumbDesignEth else plumbDesign
  if eth then IO.println "PLUMB_ETH=1: emitting plumbDesignEth (PlumbCore + PlumbEthTxStep)"
  match LambdaHDL.Check.checkDesign plumbDesign with
  | .error msg =>
    throw <| IO.userError s!"LambdaHDL static well-formedness check FAILED: {msg}"
  | .ok () =>
    IO.println "PASS: LambdaHDL.Check.checkDesign plumbDesign = .ok () (zero cycles, zero type errors!)"

  IO.FS.createDirAll "rtl/gen"
  IO.FS.writeFile "rtl/gen/plumb_design.sv"     (LambdaHDL.Backend.Verilog.emitDesign plumbDesign)
  IO.FS.writeFile "rtl/gen/plumb_design.fir"    (LambdaHDL.Backend.FIRRTL.emitDesign  plumbDesign)
  IO.FS.writeFile "rtl/gen/plumb_pin_xbar.sv"   (LambdaHDL.Backend.Verilog.emitSingleModule plumbPinXbarMod)
  IO.FS.writeFile "rtl/gen/plumb_event_xbar.sv" (LambdaHDL.Backend.Verilog.emitSingleModule plumbEventXbarMod)
  IO.FS.writeFile "rtl/gen/plumb_codec_step.sv" (LambdaHDL.Backend.Verilog.emitSingleModule plumbCodecStepMod)
  IO.FS.writeFile "rtl/gen/plumb_rx_fifo.sv"    (LambdaHDL.Backend.Verilog.emitSingleModule plumbRxFifoMod)
  IO.FS.writeFile "rtl/gen/plumb_lane_step.sv"  (LambdaHDL.Backend.Verilog.emitSingleModule plumbLaneStepMod)
  IO.FS.writeFile "rtl/gen/plumb_codec.sv"      (LambdaHDL.Backend.Verilog.emitSingleModule plumbCodecMod)
  IO.FS.writeFile "rtl/gen/plumb_lane.sv"       (LambdaHDL.Backend.Verilog.emitSingleModule plumbLaneMod)
  IO.println "Emitted full LambdaHDL hierarchical SystemVerilog + FIRRTL 4.0 to rtl/gen/"
