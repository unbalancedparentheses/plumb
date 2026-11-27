#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"

mkdir -p build/ulx3s
SRCS="src/Plumb_RTL_plumbLane.sv src/Plumb_RTL_plumbCodec.sv src/Plumb_RTL_codecStepSig.sv src/Plumb_RTL_route16Sig.sv src/Plumb_RTL_eventXbarSig.sv src/tt_um_plumb.sv fpga/ulx3s/ulx3s_plumb_top.sv"

echo "=== Synthesizing Plumb for ULX3S (Lattice ECP5-85F) ==="
yosys -p "read_verilog -sv $SRCS; synth_ecp5 -top ulx3s_plumb_top -json build/ulx3s/plumb.json" | tail -n 35

if command -v nextpnr-ecp5 >/dev/null 2>&1; then
  echo "=== Running nextpnr-ecp5 (85k, CABGA381) ==="
  nextpnr-ecp5 --85k --package CABGA381 \
    --json build/ulx3s/plumb.json \
    --lpf fpga/ulx3s/ulx3s_v20.lpf \
    --textcfg build/ulx3s/plumb.config
  if command -v ecppack >/dev/null 2>&1; then
    ecppack --compress build/ulx3s/plumb.config build/ulx3s/plumb.bit
    echo "SUCCESS: Bitstream ready at build/ulx3s/plumb.bit"
  fi
else
  echo "ECP5 synthesis JSON written to build/ulx3s/plumb.json (install nextpnr-ecp5/trellis to emit bitstream)."
fi
