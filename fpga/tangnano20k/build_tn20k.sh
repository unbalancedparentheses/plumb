#!/usr/bin/env bash
# Build a Tang Nano 20K bitstream for Plumb with the open-source Gowin flow
# (Yosys synth_gowin -> nextpnr-himbaechel -> gowin_pack). Flash with:
#   openFPGALoader -b tangnano20k build/tangnano20k/plumb.fs
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
OUT=build/tangnano20k
mkdir -p "$OUT"
SRCS="src/PlumbPinXbar.sv src/PlumbEventXbar.sv src/PlumbCodecStep.sv src/PlumbRxFifo.sv src/PlumbEthTxStep.sv src/PlumbLaneStep.sv src/PlumbVerifier.sv src/PlumbCore.sv src/tt_um_plumb.sv fpga/tangnano20k/tn20k_plumb_top.sv"

echo "=== Synthesizing Plumb for Tang Nano 20K (GW2AR-18) ==="
yosys -q -l "$OUT/yosys.log" -p "read_verilog -sv $SRCS; synth_gowin -family gw2a -top tn20k_plumb_top -json $OUT/plumb.json"
grep -A30 "Printing statistics" "$OUT/yosys.log" | tail -30 || true

echo "=== Place and route (nextpnr-himbaechel) ==="
nextpnr-himbaechel --json "$OUT/plumb.json" --write "$OUT/plumb_pnr.json" \
  --device GW2AR-LV18QN88C8/I7 --vopt family=GW2A-18C \
  --vopt cst=fpga/tangnano20k/tn20k_plumb.cst \
  --freq 49.5 2>&1 | tee "$OUT/nextpnr.log" | grep -E "Max frequency|ERROR|Info: Device utilisation|LUT|DFF" || true

gowin_pack -d GW2A-18C -o "$OUT/plumb.fs" "$OUT/plumb_pnr.json"
echo "SUCCESS: bitstream at $OUT/plumb.fs"
