#!/usr/bin/env bash
# Synthesize Plumb (`tt_um_plumb`) to the EXACT Jane Street / Tiny Tapeout
# IHP 130nm CMOS5L standard-cell library (`ihp-sg13cmos5l`) via Yosys + ABC,
# measuring exact silicon area (µm²), 8x4 tile utilization %, and pre-layout
# static timing at BOTH typical (1.20V, 25C) and worst-case slow (1.08V, 125C) corners.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PDK_DIR="$ROOT/build/pdk"
mkdir -p "$PDK_DIR"

LIB_BASE="https://raw.githubusercontent.com/IHP-GmbH/IHP-Open-PDK/main/ihp-sg13cmos5l/libs.ref/sg13cmos5l_stdcell/lib"
TYP_LIB="$PDK_DIR/sg13cmos5l_stdcell_typ_1p20V_25C.lib"
SLOW_LIB="$PDK_DIR/sg13cmos5l_stdcell_slow_1p08V_125C.lib"

if [ ! -s "$TYP_LIB" ]; then
  echo "Downloading IHP 130nm CMOS5L typical Liberty ($TYP_LIB)..."
  curl -sSL "$LIB_BASE/sg13cmos5l_stdcell_typ_1p20V_25C.lib" -o "$TYP_LIB"
fi
if [ ! -s "$SLOW_LIB" ]; then
  echo "Downloading IHP 130nm CMOS5L slow corner Liberty ($SLOW_LIB)..."
  curl -sSL "$LIB_BASE/sg13cmos5l_stdcell_slow_1p08V_125C.lib" -o "$SLOW_LIB"
fi

run_corner() {
  local name="$1"
  local lib="$2"
  local log="$ROOT/build/ihp_cmos5l_${name}.log"
  local eth=""
  if [ -f "$ROOT/src/PlumbEthTxStep.sv" ]; then eth="$ROOT/src/PlumbEthTxStep.sv"; fi
  echo "=== IHP 130nm CMOS5L Synthesis + ABC STA [${name}] ==="
  yosys -l "$log" -p "
read_verilog -sv $ROOT/src/PlumbPinXbar.sv $ROOT/src/PlumbEventXbar.sv $ROOT/src/PlumbCodecStep.sv $ROOT/src/PlumbRxFifo.sv $ROOT/src/PlumbLaneStep.sv $eth $ROOT/src/PlumbCore.sv $ROOT/src/tt_um_plumb.sv
hierarchy -check -top tt_um_plumb
synth -top tt_um_plumb -flatten
dfflibmap -liberty $lib
abc -D 20000 -liberty $lib -script +strash;scorr;ifraig;retime,{D};strash;dch,-f;map,-M,1,{D};topo;stime,-p
opt_clean -purge
stat -liberty $lib
" >/dev/null
  grep -E "mapped .* cells to|ABC: WireLoad|Chip area for module|of which used for sequential|cells$" "$log" | tail -n 10
}

run_corner "typ_1p20V_25C" "$TYP_LIB"
run_corner "slow_1p08V_125C" "$SLOW_LIB"

python3 - "$ROOT/build/ihp_cmos5l_typ_1p20V_25C.log" "$ROOT/build/ihp_cmos5l_slow_1p08V_125C.log" <<'PY'
import re, sys

TILE_AREA_UM2 = 1724.16 * 710.64  # Tiny Tapeout IHP 130nm 8x4 macro area (1,225,257 um^2)

def parse(path):
    txt = open(path).read()
    area = float(re.search(r"Chip area for module '\\tt_um_plumb':\s+([0-9.]+)", txt).group(1))
    seq = float(re.search(r"of which used for sequential elements:\s+([0-9.]+)", txt).group(1))
    dffs = int(re.search(r"mapped (\d+) \$_DFF_PN0_ cells", txt).group(1))
    m = re.search(r"Gates =\s*(\d+).*?Delay =\s*([0-9.]+)\s*ps", txt)
    gates = int(m.group(1))
    delay_ps = float(m.group(2))
    return area, seq, dffs, gates, delay_ps

for label, p in [("Typical (1.20V, 25C)", sys.argv[1]), ("Slow (1.08V, 125C)", sys.argv[2])]:
    area, seq, dffs, gates, delay_ps = parse(p)
    util = 100.0 * area / TILE_AREA_UM2
    delay_ns = delay_ps / 1000.0
    slack_ns = 20.0 - delay_ns
    fmax_mhz = 1000.0 / delay_ns
    print(f"[{label}] Cells={dffs+gates:,} ({dffs:,} DFFs + {gates:,} comb) | Area={area:,.1f} um^2 ({area/1e6:.3f} mm^2, {util:.1f}% of 8x4) | Delay={delay_ns:.2f} ns (Slack={slack_ns:+.2f} ns @ 50 MHz, pre-layout Fmax={fmax_mhz:.1f} MHz)")
    assert util < 65.0, f"Area utilization {util:.1f}% exceeds 65% target density!"
    assert delay_ns < 20.0, f"Pre-layout delay {delay_ns:.2f} ns exceeds 20 ns (50 MHz) period!"
print("PASS: Plumb fits comfortably in Tiny Tapeout 8x4 IHP 130nm CMOS5L with positive setup slack at both typ and slow corners!")
PY
