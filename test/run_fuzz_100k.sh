#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

mkdir -p build/fuzz
verilator --cc --exe --build -j 0 \
  --Mdir build/fuzz \
  --top-module tt_um_plumb \
  -Isrc \
  src/PlumbPinXbar.sv \
  src/PlumbEventXbar.sv \
  src/PlumbCodecStep.sv \
  src/PlumbRxFifo.sv \
  src/PlumbEthTxStep.sv \
  src/PlumbLaneStep.sv \
  src/PlumbVerifier.sv \
  src/PlumbCore.sv \
  src/tt_um_plumb.sv \
  test/fuzz_100k.cpp \
  -o Vfuzz_100k >/dev/null

./build/fuzz/Vfuzz_100k .lake/build/bin/plumb-golden "${1:-100000}" | tee build/fuzz/coverage_summary.txt
