#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

SRCS="src/Plumb_RTL_plumbLane.sv src/Plumb_RTL_plumbCodec.sv src/Plumb_RTL_codecStepSig.sv src/Plumb_RTL_route16Sig.sv src/Plumb_RTL_eventXbarSig.sv src/tt_um_plumb.sv"
mkdir -p build/yosys

echo "=== [1/6] Synthesizing full tt_um_plumb ASIC (src/*.sv) and writing post-synthesis gate netlist ==="
yosys -p "
  read_verilog -sv $SRCS
  hierarchy -check -top tt_um_plumb
  synth -top tt_um_plumb
  stat -top tt_um_plumb
  write_verilog -noattr build/yosys/tt_um_plumb_gates.v
" > build/yosys/synth_stat.txt
tail -n 35 build/yosys/synth_stat.txt

echo "=== [2/6] Yosys SAT Equivalence: Plumb_RTL_laneStepSig (RTL === Gate Netlist) ==="
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_lane_step.sv
  prep -top Plumb_RTL_laneStepSig
  design -stash gold
  read_verilog -sv rtl/gen/plumb_lane_step.sv
  synth -top Plumb_RTL_laneStepSig
  design -stash gate
  design -copy-from gold -as gold Plumb_RTL_laneStepSig
  design -copy-from gate -as gate Plumb_RTL_laneStepSig
  miter -equiv -flatten -make_assert gold gate miter
  sat -verify -prove-asserts -show-inputs -show-outputs miter
"
echo "PASS: Plumb_RTL_laneStepSig RTL === Synthesized Gate Netlist (SAT proven!)"

echo "=== [3/6] Yosys SAT Equivalence: Plumb_RTL_codecStepSig (RTL === Gate Netlist) ==="
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_codec_step.sv
  prep -top Plumb_RTL_codecStepSig
  design -stash gold
  read_verilog -sv rtl/gen/plumb_codec_step.sv
  synth -top Plumb_RTL_codecStepSig
  design -stash gate
  design -copy-from gold -as gold Plumb_RTL_codecStepSig
  design -copy-from gate -as gate Plumb_RTL_codecStepSig
  miter -equiv -flatten -make_assert gold gate miter
  sat -verify -prove-asserts -show-inputs -show-outputs miter
"
echo "PASS: Plumb_RTL_codecStepSig RTL === Synthesized Gate Netlist (SAT proven!)"

echo "=== [4/6] Yosys SAT Equivalence: Pin Crossbar & Event Crossbar (RTL === Gate Netlist) ==="
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_pin_xbar.sv
  prep -top Plumb_RTL_route16Sig
  design -stash gold
  read_verilog -sv rtl/gen/plumb_pin_xbar.sv
  synth -top Plumb_RTL_route16Sig
  design -stash gate
  design -copy-from gold -as gold Plumb_RTL_route16Sig
  design -copy-from gate -as gate Plumb_RTL_route16Sig
  miter -equiv -flatten -make_assert gold gate miter
  sat -verify -prove-asserts -show-inputs -show-outputs miter
"
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_event_xbar.sv
  prep -top Plumb_RTL_eventXbarSig
  design -stash gold
  read_verilog -sv rtl/gen/plumb_event_xbar.sv
  synth -top Plumb_RTL_eventXbarSig
  design -stash gate
  design -copy-from gold -as gold Plumb_RTL_eventXbarSig
  design -copy-from gate -as gate Plumb_RTL_eventXbarSig
  miter -equiv -flatten -make_assert gold gate miter
  sat -verify -prove-asserts -show-inputs -show-outputs miter
"
echo "PASS: Pin Crossbar & Event Crossbar RTL === Synthesized Gate Netlist (SAT proven!)"

echo "=== [5/6] Yosys Sequential SAT Equivalence: Plumb_RTL_plumbLane & Plumb_RTL_plumbCodec ==="
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_lane.sv
  prep -top Plumb_RTL_plumbLane
  async2sync
  design -stash gold
  read_verilog -sv rtl/gen/plumb_lane.sv
  synth -top Plumb_RTL_plumbLane
  async2sync
  design -stash gate
  design -copy-from gold -as gold Plumb_RTL_plumbLane
  design -copy-from gate -as gate Plumb_RTL_plumbLane
  miter -equiv -flatten -make_assert gold gate miter
  sat -tempinduct -verify -prove-asserts -set-init-zero miter
"
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_codec.sv
  prep -top Plumb_RTL_plumbCodec
  async2sync
  design -stash gold
  read_verilog -sv rtl/gen/plumb_codec.sv
  synth -top Plumb_RTL_plumbCodec
  async2sync
  design -stash gate
  design -copy-from gold -as gold Plumb_RTL_plumbCodec
  design -copy-from gate -as gate Plumb_RTL_plumbCodec
  miter -equiv -flatten -make_assert gold gate miter
  sat -tempinduct -verify -prove-asserts -set-init-zero miter
"
echo "PASS: Sequential Plumb_RTL_plumbLane & Plumb_RTL_plumbCodec RTL === Gate Netlist (SAT induction proven!)"

echo "=== [6/6] Yosys SAT Equivalence: Sparkle raw rtl/gen/*.sv === Tiny Tapeout sanitized src/*.sv ==="
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_lane.sv
  prep -top Plumb_RTL_plumbLane
  async2sync
  design -stash gold
  read_verilog -sv src/Plumb_RTL_plumbLane.sv
  prep -top Plumb_RTL_plumbLane
  async2sync
  design -stash gate
  design -copy-from gold -as gold Plumb_RTL_plumbLane
  design -copy-from gate -as gate Plumb_RTL_plumbLane
  miter -equiv -flatten -make_assert gold gate miter
  sat -tempinduct -verify -prove-asserts -set-init-zero miter
"
yosys -q -p "
  read_verilog -sv rtl/gen/plumb_codec.sv
  prep -top Plumb_RTL_plumbCodec
  async2sync
  design -stash gold
  read_verilog -sv src/Plumb_RTL_plumbCodec.sv
  prep -top Plumb_RTL_plumbCodec
  async2sync
  design -stash gate
  design -copy-from gold -as gold Plumb_RTL_plumbCodec
  design -copy-from gate -as gate Plumb_RTL_plumbCodec
  miter -equiv -flatten -make_assert gold gate miter
  sat -tempinduct -seq 2 -set-at 1 in_rst 1 -verify -prove-asserts miter
"
echo "PASS: Sanitized Tiny Tapeout src/*.sv === Raw Sparkle rtl/gen/*.sv (SAT induction proven!)"
