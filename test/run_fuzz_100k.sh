#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

# SRC_DIR and FUZZ_BUILD can point elsewhere (mutation testing runs the fuzzer on a mutated copy).
SRC="${SRC_DIR:-src}"
OUT="${FUZZ_BUILD:-build/fuzz}"
mkdir -p "$OUT"
verilator --cc --exe --build -j 0 \
  --Mdir "$OUT" \
  --top-module tt_um_plumb \
  -I"$SRC" \
  "$SRC"/PlumbPinXbar.sv \
  "$SRC"/PlumbEventXbar.sv \
  "$SRC"/PlumbCodecStep.sv \
  "$SRC"/PlumbRxFifo.sv \
  "$SRC"/PlumbEthTxStep.sv \
  "$SRC"/PlumbLaneStep.sv \
  "$SRC"/PlumbVerifier.sv \
  "$SRC"/PlumbCore.sv \
  "$SRC"/tt_um_plumb.sv \
  test/fuzz_100k.cpp \
  -o Vfuzz_100k >/dev/null

"$OUT"/Vfuzz_100k .lake/build/bin/plumb-golden "${1:-100000}" | tee "$OUT"/coverage_summary.txt
