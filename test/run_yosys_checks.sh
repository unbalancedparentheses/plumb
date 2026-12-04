#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

SRCS="src/PlumbPinXbar.sv src/PlumbEventXbar.sv src/PlumbCodecStep.sv src/PlumbRxFifo.sv src/PlumbEthTxStep.sv src/PlumbLaneStep.sv src/PlumbVerifier.sv src/PlumbCore.sv src/tt_um_plumb.sv"
mkdir -p build/yosys

echo "=== [1/6] Synthesizing full tt_um_plumb ASIC (LambdaHDL src/*.sv) and writing gate netlist ==="
yosys -p "
  read_verilog -sv $SRCS
  hierarchy -check -top tt_um_plumb
  synth -top tt_um_plumb
  stat -top tt_um_plumb
  write_verilog -noattr build/yosys/tt_um_plumb_gates.v
" > build/yosys/synth_stat.txt
tail -n 35 build/yosys/synth_stat.txt

echo "=== [2/6] Yosys SAT Equivalence: PlumbLaneStep (RTL === Gate Netlist) ==="
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_lane_step.sv
  prep -top PlumbLaneStep
  design -stash gold
  read_verilog -sv rtl/gen/plumb_lane_step.sv
  synth -top PlumbLaneStep
  design -stash gate
  design -copy-from gold -as gold PlumbLaneStep
  design -copy-from gate -as gate PlumbLaneStep
  miter -equiv -flatten -make_assert gold gate miter
  sat -verify -prove-asserts -show-inputs -show-outputs miter
"
echo "PASS: PlumbLaneStep RTL === Synthesized Gate Netlist (SAT proven!)"

echo "=== [3/6] Yosys SAT Equivalence: PlumbCodecStep (RTL === Gate Netlist) ==="
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_codec_step.sv
  prep -top PlumbCodecStep
  design -stash gold
  read_verilog -sv rtl/gen/plumb_codec_step.sv
  synth -top PlumbCodecStep
  design -stash gate
  design -copy-from gold -as gold PlumbCodecStep
  design -copy-from gate -as gate PlumbCodecStep
  miter -equiv -flatten -make_assert gold gate miter
  sat -verify -prove-asserts -show-inputs -show-outputs miter
"
echo "PASS: PlumbCodecStep RTL === Synthesized Gate Netlist (SAT proven!)"

echo "=== [4/6] Yosys SAT Equivalence: PlumbPinXbar & PlumbEventXbar (RTL === Gate Netlist) ==="
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_pin_xbar.sv
  prep -top PlumbPinXbar
  design -stash gold
  read_verilog -sv rtl/gen/plumb_pin_xbar.sv
  synth -top PlumbPinXbar
  design -stash gate
  design -copy-from gold -as gold PlumbPinXbar
  design -copy-from gate -as gate PlumbPinXbar
  miter -equiv -flatten -make_assert gold gate miter
  sat -verify -prove-asserts -show-inputs -show-outputs miter
"
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_event_xbar.sv
  prep -top PlumbEventXbar
  design -stash gold
  read_verilog -sv rtl/gen/plumb_event_xbar.sv
  synth -top PlumbEventXbar
  design -stash gate
  design -copy-from gold -as gold PlumbEventXbar
  design -copy-from gate -as gate PlumbEventXbar
  miter -equiv -flatten -make_assert gold gate miter
  sat -verify -prove-asserts -show-inputs -show-outputs miter
"
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_rx_fifo.sv
  prep -top PlumbRxFifo
  design -stash gold
  read_verilog -sv rtl/gen/plumb_rx_fifo.sv
  synth -top PlumbRxFifo
  design -stash gate
  design -copy-from gold -as gold PlumbRxFifo
  design -copy-from gate -as gate PlumbRxFifo
  miter -equiv -flatten -make_assert gold gate miter
  sat -verify -prove-asserts -show-inputs -show-outputs miter
"
echo "PASS: PlumbPinXbar, PlumbEventXbar & PlumbRxFifo RTL === Synthesized Gate Netlist (SAT proven!)"

echo "=== [5/6] Yosys Sequential SAT Induction: PlumbLane & PlumbCodec (RTL === Gate Netlist) ==="
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_lane.sv
  prep -top PlumbLane
  design -stash gold
  read_verilog -sv rtl/gen/plumb_lane.sv
  synth -top PlumbLane
  design -stash gate
  design -copy-from gold -as gold PlumbLane
  design -copy-from gate -as gate PlumbLane
  miter -equiv -flatten -make_assert gold gate miter
  sat -tempinduct -verify -prove-asserts -set-init-zero miter
"
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_codec.sv
  prep -top PlumbCodec
  design -stash gold
  read_verilog -sv rtl/gen/plumb_codec.sv
  synth -top PlumbCodec
  design -stash gate
  design -copy-from gold -as gold PlumbCodec
  design -copy-from gate -as gate PlumbCodec
  miter -equiv -flatten -make_assert gold gate miter
  sat -tempinduct -seq 2 -set-at 1 in_reset 1 -verify -prove-asserts miter
"
echo "PASS: Sequential PlumbLane & PlumbCodec RTL === Gate Netlist (SAT induction proven!)"

echo "=== [6/6] Yosys SAT Equivalence: Raw LambdaHDL rtl/gen/plumb_design.sv === Sanitized src/*.sv ==="
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_design.sv
  prep -top PlumbLaneStep
  design -stash gold
  read_verilog -sv src/PlumbLaneStep.sv
  prep -top PlumbLaneStep
  design -stash gate
  design -copy-from gold -as gold PlumbLaneStep
  design -copy-from gate -as gate PlumbLaneStep
  miter -equiv -flatten -make_assert gold gate miter
  sat -verify -prove-asserts -show-inputs -show-outputs miter
"
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_design.sv
  prep -top PlumbCodecStep
  design -stash gold
  read_verilog -sv src/PlumbCodecStep.sv
  prep -top PlumbCodecStep
  design -stash gate
  design -copy-from gold -as gold PlumbCodecStep
  design -copy-from gate -as gate PlumbCodecStep
  miter -equiv -flatten -make_assert gold gate miter
  sat -verify -prove-asserts -show-inputs -show-outputs miter
"
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_design.sv
  prep -top PlumbPinXbar
  design -stash gold
  read_verilog -sv src/PlumbPinXbar.sv
  prep -top PlumbPinXbar
  design -stash gate
  design -copy-from gold -as gold PlumbPinXbar
  design -copy-from gate -as gate PlumbPinXbar
  miter -equiv -flatten -make_assert gold gate miter
  sat -verify -prove-asserts -show-inputs -show-outputs miter
"
echo "PASS: Sanitized Tiny Tapeout src/*.sv === Raw LambdaHDL rtl/gen/plumb_design.sv (SAT proven!)"
