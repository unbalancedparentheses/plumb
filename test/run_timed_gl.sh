#!/usr/bin/env bash
# Timed gate-level simulation and static timing of the ROUTED netlist that Tiny Tapeout's
# CI produced (release layout-cb02e83: tt_um_plumb.v.gz + tt_um_plumb.nom.spef.gz).
#
#   ./test/run_timed_gl.sh           # STA at slow/typ/fast + quick timed sim (slow, 50 MHz)
#   ./test/run_timed_gl.sh --full    # ... + every cocotb test at slow 50 MHz, slow 60 MHz,
#                                    #     fast 50 MHz (min delays: the hold-side run)
#
# Overrides: RUNS="slow:20000 fast:20000"  (corner:period_ps list for the timed sim)
#            TESTS="regex"  (test-name filter)   JOBS=N  (parallel simulator processes, default 8)
#
# Method (docs/TIMING_GL.md):
#   [1] OpenSTA (OpenROAD's `sta`) reads the routed netlist, the extracted SPEF and the
#       pinned IHP-Open-PDK Liberty for each corner (scripts/sta_routed.tcl): worst
#       setup/hold slack at 50 MHz per path class, Fmax, critical paths, and an SDF.
#   [2] scripts/sdf_for_icarus.py turns that SDF into one Icarus can use (it reads only
#       the typical field) and generates a setup/hold monitor for all 4,808 flip-flops
#       (Icarus does not evaluate $setuphold).
#   [3] Icarus (-gspecify -ginterconnect) simulates the routed netlist with the PDK's
#       cell models and $sdf_annotate; cocotb runs test/test_plumb.py, still in cycle
#       lockstep with the Lean golden model, with the real clock period. Outputs are
#       sampled and the next inputs driven half a period after each rising edge.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

FULL=0
[ "${1:-}" = "--full" ] && FULL=1

OUT="$ROOT/build/timed_gl"
PDK="$ROOT/build/pdk/timed_gl"
mkdir -p "$OUT" "$PDK"

# Same IHP-Open-PDK commit as the Tiny Tapeout flow that produced the layout
# (docs/layout/pdk.json) and as test/run_routed_equiv.sh.
PDK_REV=89d42ee6d2fd9b50b86a1aada6fee6673c3e6008
PDK_URL="https://raw.githubusercontent.com/IHP-GmbH/IHP-Open-PDK/$PDK_REV/ihp-sg13cmos5l/libs.ref/sg13cmos5l_stdcell"
fetch() { # url dest sha256
  if [ ! -s "$2" ]; then curl -sSfL "$1" -o "$2"; fi
  echo "$3  $2" | sha256sum -c --quiet - || { echo "FAIL: checksum mismatch for $2" >&2; exit 1; }
}
fetch "$PDK_URL/lib/sg13cmos5l_stdcell_slow_1p08V_125C.lib" "$PDK/sg13cmos5l_stdcell_slow_1p08V_125C.lib" 3ee222c580ba33acb2131ac2bf224ff8ee9700751835b73aaec72b670bb31d3c
fetch "$PDK_URL/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib"  "$PDK/sg13cmos5l_stdcell_typ_1p20V_25C.lib"  34163f3e7de9f854afac57332ba06f1739b78e7ac35660a8a5ddd39c570124ad
fetch "$PDK_URL/lib/sg13cmos5l_stdcell_fast_1p32V_m40C.lib" "$PDK/sg13cmos5l_stdcell_fast_1p32V_m40C.lib" af12d75a72d19648fa690027d29843fbae550aa91f4e40dd3339c7116d6e425d
fetch "$PDK_URL/verilog/sg13cmos5l_stdcell.v" "$PDK/sg13cmos5l_stdcell.v" 485945f1b167daa68354548f46c95bdbff7d931516fc5b4edd47f2e2cd555735
fetch "$PDK_URL/verilog/sg13cmos5l_udp.v"     "$PDK/sg13cmos5l_udp.v"     5491a3edf7468792b5222e7abe057e0583a407c01b2086d4fd44a55b6cf88055

for f in tt_um_plumb.v.gz tt_um_plumb.nom.spef.gz; do
  [ -s "$OUT/$f" ] || gh release download layout-cb02e83 -R unbalancedparentheses/plumb -p "$f" -D "$OUT" --clobber
done
echo "c3b220a763bd16960dfcb4050221133ca41d944988f569a7925610c03dafa967  $OUT/tt_um_plumb.v.gz" | sha256sum -c --quiet -
echo "242a4090e6d2152642b2fc9ccbafb83ed5f371aa99529f0cbdf39c4da69f817a  $OUT/tt_um_plumb.nom.spef.gz" | sha256sum -c --quiet -
gzip -dc "$OUT/tt_um_plumb.v.gz" > "$OUT/tt_um_plumb.routed.v"
gzip -dc "$OUT/tt_um_plumb.nom.spef.gz" > "$OUT/tt_um_plumb.nom.spef"
# The simulator reads the netlist without fill/decap/antenna instances (no outputs, no
# logic): 112,054 -> 48,598 instances, which cuts Icarus's SDF annotation time (it looks
# every instance name up linearly) from 692 s to 280 s per process on an idle machine.
grep -vE '^ sg13cmos5l_(fill|decap)_[0-9]+ [A-Za-z0-9_]+ \(\);$|^ sg13cmos5l_antennanp ' \
  "$OUT/tt_um_plumb.routed.v" > "$OUT/tt_um_plumb.sim.v"

# ---------------------------------------------------------------------------
echo "=== [1/3] OpenSTA on the routed netlist + SPEF ($(sta -version 2>/dev/null || echo '?')) ==="
declare -A LIBNAME=([slow]=slow_1p08V_125C [typ]=typ_1p20V_25C [fast]=fast_1p32V_m40C)
for c in slow typ fast; do  # ~20 s each
  LIB="$PDK/sg13cmos5l_stdcell_${LIBNAME[$c]}.lib" NETLIST="$OUT/tt_um_plumb.routed.v" \
    SPEF="$OUT/tt_um_plumb.nom.spef" CORNER=$c OUT="$OUT" \
    sta -no_splash -exit scripts/sta_routed.tcl > "$OUT/sta_$c.log" 2>&1 \
    || { echo "FAIL: sta failed, see $OUT/sta_$c.log" >&2; exit 1; }
done
printf '%-5s %-28s %-28s %-9s %s\n' corner "setup slack @50MHz r2r/in/out" "hold slack r2r/in/out" "Fmax" "r2r slack @60MHz"
for c in slow typ fast; do
  IFS=, read -r _ sr si so _ hr hi ho _ _ _ _ _ fm _ s60 _ < "$OUT/sta_$c.csv"
  printf '%-5s %-28s %-28s %-9s %s\n' "$c" "$sr / $si / $so ns" "$hr / $hi / $ho ns" "$fm MHz" "$s60 ns"
done
grep -h "^Startpoint\|^Endpoint" "$OUT/sta_slow.rpt" | head -2 | sed 's/^/  slow critical path: /'

# ---------------------------------------------------------------------------
echo "=== [2/3] Icarus-ready SDF + flip-flop setup/hold monitor ==="
# slow and typ: late (max) delays, the setup-critical view; fast: early (min) delays,
# the hold-critical view.
python3 -I scripts/sdf_for_icarus.py "$OUT/tt_um_plumb_slow.sdf" max "$OUT/slow_icarus.sdf" "$OUT/slow_monitor.v" tb_timed.user_project "$OUT/tt_um_plumb.sim.v"
python3 -I scripts/sdf_for_icarus.py "$OUT/tt_um_plumb_typ.sdf"  max "$OUT/typ_icarus.sdf"  "$OUT/typ_monitor.v"  tb_timed.user_project "$OUT/tt_um_plumb.sim.v"
python3 -I scripts/sdf_for_icarus.py "$OUT/tt_um_plumb_fast.sdf" min "$OUT/fast_icarus.sdf" "$OUT/fast_monitor.v" tb_timed.user_project "$OUT/tt_um_plumb.sim.v"

# ---------------------------------------------------------------------------
# The Lean golden model the tests run in lockstep with (test_plumb.py skips the lockstep
# silently if the binary is missing, so build it here).
lake build plumb-golden
[ -x .lake/build/bin/plumb-golden ] || { echo "FAIL: no plumb-golden" >&2; exit 1; }
QUICK_TESTS='^test_(01_uart_tx_and_crossbar|02_uart_rx|03_spi_master_full_duplex|12_manchester_codec_loopback)$'
if [ -z "${RUNS:-}" ]; then
  if [ "$FULL" = 1 ]; then RUNS="slow:20000 slow:16666 fast:20000"; else RUNS="slow:20000"; fi
fi
if [ -z "${TESTS:-}" ] && [ "$FULL" = 0 ]; then TESTS="$QUICK_TESTS"; fi

# Longest tests first (cycle counts from the RTL run), so the pool finishes evenly.
ALL_TESTS=$(grep -A1 '^@cocotb.test' test/test_plumb.py | sed -n 's/^async def \(test_[A-Za-z0-9_]*\).*/\1/p')
LONG_FIRST="test_11_onewire_single_pin_master test_15_ethernet_10baset_udp_pcap test_10_ws2812b_neopixel
test_16_live_streaming_10baset_ethernet test_17_can20_open_drain_frame test_output_crossbar_all_routes
test_08_usb_ls_bidirectional_hid_enumeration test_13_usb_ls_8byte_hid_keyboard_report"
SEL_TESTS=$( (echo "$LONG_FIRST" | tr ' ' '\n'; echo "$ALL_TESTS") | awk 'NF && !seen[$0]++' \
  | grep -xF "$ALL_TESTS" | grep -E "${TESTS:-.}")
JOBS=${JOBS:-8}  # each process is single-threaded, ~0.5 GB

echo "=== [3/3] Timed gate-level cocotb runs: $RUNS; $(echo "$SEL_TESTS" | wc -l) tests each, $JOBS processes in parallel ==="
# One simulator process per (run, test): the tests are independent (each starts from its
# own reset), so all runs share one pool and use every core. Each process holds the
# annotated netlist (~0.5 GB) and spends ~5 minutes in $sdf_annotate before time 0.
run_one() { # corner period_ps test
  local c=$1 ps=$2 t=$3 tag="$1_$2ps" t0=$SECONDS
  PLUMB_CLK_PS="$ps" PLUMB_SAMPLE_PS=$((ps / 2)) COCOTB_RESULTS_FILE="$OUT/$tag/$t.xml" \
  make -s -C test -f Makefile.timed CORNER="$c" NETLIST="$OUT/tt_um_plumb.sim.v" PDK_V="$PDK" \
    SDF="$OUT/${c}_icarus.sdf" MONITOR="$OUT/${c}_monitor.v" COCOTB_TEST_FILTER="^test_plumb\\.$t\$" \
    > "$OUT/$tag/$t.log" 2>&1 || true
  echo $((SECONDS - t0)) > "$OUT/$tag/$t.secs"
}
export -f run_one
export OUT PDK

jobs_list=""
for run in $RUNS; do
  c="${run%%:*}"; ps="${run##*:}"
  rm -rf "${OUT:?}/${c}_${ps}ps"; mkdir -p "$OUT/${c}_${ps}ps"
  # Compile once per corner; every process of that corner shares sim_build_timed/<corner>/sim.vvp.
  make -s -C test -f Makefile.timed CORNER="$c" NETLIST="$OUT/tt_um_plumb.sim.v" PDK_V="$PDK" \
    SDF="$OUT/${c}_icarus.sdf" MONITOR="$OUT/${c}_monitor.v" "sim_build_timed/$c/sim.vvp" \
    > "$OUT/${c}_${ps}ps/compile.log" 2>&1 || { echo "FAIL: compile, see $OUT/${c}_${ps}ps/compile.log" >&2; exit 1; }
done
# Interleave the runs test by test, so the longest tests of every run start first.
for t in $SEL_TESTS; do for run in $RUNS; do jobs_list+="${run%%:*} ${run##*:} $t"$'\n'; done; done
t0=$SECONDS
printf '%s' "$jobs_list" | xargs -P "$JOBS" -L1 bash -c 'run_one "$@"' _
echo "  all runs: $((SECONDS - t0)) s wall"

rc=0
set +e +o pipefail  # the summary only reads logs; a missing file must not abort it
for run in $RUNS; do
  c="${run%%:*}"; ps="${run##*:}"; tag="${c}_${ps}ps"
  printf '  --- %s corner, %.2f MHz (period %s ps; outputs sampled, next inputs driven %s ps after each edge)\n' \
    "$c" "$(awk "BEGIN{print 1e6/$ps}")" "$ps" $((ps / 2))
  printf '  %-50s %-6s %9s %8s %5s %10s %10s\n' test result "sim(us)" "wall(s)" viol "setup(ns)" "hold(ns)"
  for t in $SEL_TESTS; do
    log="$OUT/$tag/$t.log"; xml="$OUT/$tag/$t.xml"
    res=FAIL
    if grep -q '<testcase ' "$xml" 2>/dev/null && ! grep -q '<failure\|<error' "$xml"; then res=PASS; fi
    [ "$(grep -c "SDF ERROR" "$log")" = 0 ] || res=SDFERR
    simus=$(sed -n 's/.*name="sim_time_duration" value="\([0-9.]*\)".*/\1/p' "$xml" 2>/dev/null | awk '{printf "%.1f", $1 / 1000}')
    viol=$(sed -n 's/.*TIMING MONITOR: .*, \([0-9]*\) setup\/hold violations.*/\1/p' "$log")
    ws=$(sed -n 's/.*worst observed setup slack \(-\{0,1\}[0-9.]*\) ns.*/\1/p' "$log")
    wh=$(sed -n 's/.*worst observed hold slack \(-\{0,1\}[0-9.]*\) ns.*/\1/p' "$log")
    printf '  %-50s %-6s %9s %8s %5s %10s %10s\n' "$t" "$res" "${simus:-?}" "$(cat "$OUT/$tag/$t.secs")" "${viol:-?}" "${ws:-?}" "${wh:-?}"
  done | tee "$OUT/summary_$tag.txt"
  grep -h "TIMING VIOLATION" "$OUT/$tag"/*.log | head -5 | sed 's/^/  /'
  # 50 MHz (or slower) is the design target: a failed test, an SDF error or a single
  # setup/hold violation fails the script. Faster clocks are characterisation runs.
  if [ "$ps" -ge 20000 ] && awk '$2 != "PASS" || $5 != "0" {bad = 1} END {exit !bad}' "$OUT/summary_$tag.txt"; then
    rc=1
  fi
done
# With the antenna diodes still in, Icarus could not place the INTERCONNECT delay on one
# branch of each top-level input port that had two sinks (14 wires, < 0.1 ns). With them
# stripped this is 0; still counted, in case a different netlist brings it back.
first=$(echo "$SEL_TESTS" | head -1); c1="${RUNS%%:*}"; r1="${RUNS%% *}"
echo "  input-port wire delays Icarus could not annotate: $(grep -c 'Could not insert intermodpath' "$OUT/${c1}_${r1##*:}ps/$first.log")"
if [ "$rc" = 0 ]; then echo "PASS: timed gate-level runs ($RUNS)"; else echo "FAIL: see $OUT/<corner>_<period>ps/" >&2; fi
exit $rc
