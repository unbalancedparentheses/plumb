#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

mkdir -p build/fuzz
verilator --cc --exe --build -j 0 \
  --Mdir build/fuzz \
  --top-module tt_um_plumb \
  -Isrc \
  src/Plumb_RTL_plumbLane.sv \
  src/Plumb_RTL_plumbCodec.sv \
  src/Plumb_RTL_codecStepSig.sv \
  src/Plumb_RTL_route16Sig.sv \
  src/Plumb_RTL_eventXbarSig.sv \
  src/tt_um_plumb.sv \
  test/fuzz_100k.cpp \
  -o Vfuzz_100k >/dev/null

./build/fuzz/Vfuzz_100k .lake/build/bin/plumb-golden "${1:-100000}" | tee build/fuzz/coverage_summary.txt
