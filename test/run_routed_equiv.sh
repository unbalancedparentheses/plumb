#!/usr/bin/env bash
# Formal equivalence: src/*.sv (top tt_um_plumb) === the ROUTED, post-place-and-route
# gate netlist that Tiny Tapeout's own CI produced (commit cb02e83, run 46911267757,
# release asset `layout-cb02e83/tt_um_plumb.v.gz`).
#
#   ./test/run_routed_equiv.sh            # cell-model check + equivalence proof
#   ./test/run_routed_equiv.sh --mutants  # ... plus the negative control (planted bugs must FAIL)
#
# Overrides: NETLIST=/path/to/tt_um_plumb.v[.gz] checks another routed netlist.
#
# Method (details and caveats: docs/VERIFICATION.md, "Routed-netlist equivalence"):
#   [1] Cell models. Yosys cannot read the IHP Verilog models (they are built on UDPs), so
#       the netlist is interpreted through the Liberty `function`/`ff` groups (read_liberty).
#       To avoid trusting Liberty blindly, every cell type used in the netlist is first
#       simulated in Icarus against the PDK's own Verilog/UDP model: exhaustively for
#       combinational cells, 2,000 random clock/reset/data steps for the flip-flop.
#   [2] Gold = src/*.sv elaborated by Yosys (proc, flatten, memories mapped to FFs).
#       Gate = routed netlist + Liberty models, flattened. Fill/decap/antenna cells have no
#       outputs and vanish; tie cells become constants; buffers and hold-delay cells become
#       wires. The netlist has no power pins, so USE_POWER_PINS plays no role.
#   [3] equiv_make pairs the 24 output bits and every register bit by name.
#       (a) reset lemma: with rst_n = 0, every pair agrees one clock later, from ANY state.
#       (b) induction (equiv_induct): if every register pair agrees at cycle t, then all
#           outputs agree at t and all pairs agree at t+1, for every input.
#       (a)+(b): after one reset clock, the routed netlist and src/ produce identical
#       outputs forever, whatever the power-up state. equiv_status -assert fails the run if
#       ANY point stays unproven.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

RUN_MUTANTS=0
[ "${1:-}" = "--mutants" ] && RUN_MUTANTS=1

OUT="$ROOT/build/routed_equiv"
PDK="$ROOT/build/pdk/routed_equiv"
mkdir -p "$OUT" "$PDK"

# IHP-Open-PDK commit used by the Tiny Tapeout flow that produced the netlist
# (docs/layout/pdk.json: PDK_VERSION).
PDK_REV=89d42ee6d2fd9b50b86a1aada6fee6673c3e6008
PDK_URL="https://raw.githubusercontent.com/IHP-GmbH/IHP-Open-PDK/$PDK_REV/ihp-sg13cmos5l/libs.ref/sg13cmos5l_stdcell"
LIB="$PDK/sg13cmos5l_stdcell_typ_1p20V_25C.lib"
CELLS_V="$PDK/sg13cmos5l_stdcell.v"
UDP_V="$PDK/sg13cmos5l_udp.v"

fetch() { # url dest sha256
  if [ ! -s "$2" ]; then curl -sSfL "$1" -o "$2"; fi
  echo "$3  $2" | sha256sum -c --quiet - || { echo "FAIL: checksum mismatch for $2" >&2; exit 1; }
}
fetch "$PDK_URL/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib" "$LIB" 34163f3e7de9f854afac57332ba06f1739b78e7ac35660a8a5ddd39c570124ad
fetch "$PDK_URL/verilog/sg13cmos5l_stdcell.v" "$CELLS_V" 485945f1b167daa68354548f46c95bdbff7d931516fc5b4edd47f2e2cd555735
fetch "$PDK_URL/verilog/sg13cmos5l_udp.v" "$UDP_V" 5491a3edf7468792b5222e7abe057e0583a407c01b2086d4fd44a55b6cf88055

GATE="$OUT/tt_um_plumb.routed.v"
if [ -n "${NETLIST:-}" ]; then
  case "$NETLIST" in *.gz) gzip -dc "$NETLIST" > "$GATE" ;; *) cp "$NETLIST" "$GATE" ;; esac
else
  if [ ! -s "$OUT/tt_um_plumb.v.gz" ]; then
    gh release download layout-cb02e83 -R unbalancedparentheses/plumb -p 'tt_um_plumb.v.gz' -D "$OUT" --clobber
  fi
  echo "c3b220a763bd16960dfcb4050221133ca41d944988f569a7925610c03dafa967  $OUT/tt_um_plumb.v.gz" | sha256sum -c --quiet -
  gzip -dc "$OUT/tt_um_plumb.v.gz" > "$GATE"
fi

SRCS="src/PlumbPinXbar.sv src/PlumbEventXbar.sv src/PlumbCodecStep.sv src/PlumbRxFifo.sv src/PlumbEthTxStep.sv src/PlumbLaneStep.sv src/PlumbVerifier.sv src/PlumbCore.sv src/tt_um_plumb.sv"

echo "=== Routed netlist: $(grep -cE '^ sg13cmos5l_' "$GATE") cell instances ==="
grep -oE '^ sg13cmos5l_\w+' "$GATE" | sed 's/^ //' | sort | uniq -c | sort -rn > "$OUT/cell_usage.txt"
awk '{print $2}' "$OUT/cell_usage.txt" | sort > "$OUT/cells_used.txt"
if grep -qE 'VDD|VSS|VPWR|VGND' "$GATE"; then
  echo "FAIL: netlist has power pins; this script assumes a netlist without them" >&2; exit 1
fi

# ---------------------------------------------------------------------------
echo "=== [1/3] Liberty functional models === PDK Verilog/UDP models (every used cell) ==="
yosys -q -p "read_liberty -ignore_miss_func $LIB; write_verilog -noattr $OUT/liberty_models.v"
sed 's/^module sg13cmos5l_/module lib_sg13cmos5l_/' "$OUT/liberty_models.v" > "$OUT/liberty_models_pfx.v"
python3 -I - "$OUT/liberty_models_pfx.v" "$OUT/cells_used.txt" "$OUT/cellcheck_tb.v" <<'PY'
import re, sys, random
libv, cells_file, out = sys.argv[1:4]
text = open(libv).read()
used = [l.strip() for l in open(cells_file) if l.strip()]
mods = {}
for m in re.finditer(r'module lib_(\w+)\(([^)]*)\);(.*?)endmodule', text, re.S):
    body = m.group(3)
    mods[m.group(1)] = (re.findall(r'^\s*input (\w+);', body, re.M),
                        re.findall(r'^\s*output (\w+);', body, re.M),
                        'always @' in body)
decl, body, rnd = [], [], random.Random(1)
for c in used:
    if c not in mods:
        sys.exit(f'no Liberty model for {c}')
    ins, outs, seq = mods[c]
    if not outs:
        continue  # physical-only (fill/decap/antenna): no logic to check
    decl += [f'reg {c}_{s};' for s in ins] + [f'wire {c}_{o}_pdk, {c}_{o}_lib;' for o in outs]
    for tag, mod in (('pdk', c), ('lib', 'lib_' + c)):
        conns = [f'.{s}({c}_{s})' for s in ins] + [f'.{o}({c}_{o}_{tag})' for o in outs]
        decl.append(f'{mod} u_{tag}_{c} ({", ".join(conns)});')
    bad = ' || '.join(f'({c}_{o}_pdk !== {c}_{o}_lib)' for o in outs)
    show = ', '.join(f'{c}_{o}_pdk, {c}_{o}_lib' for o in outs)
    if not seq:
        body.append(f'for (v = 0; v < {1 << len(ins)}; v = v + 1) begin')
        body += [f'  {c}_{s} = v[{i}];' for i, s in enumerate(ins)]
        body.append(f'  #1; checked = checked + 1;')
        body.append(f'  if ({bad}) begin errors = errors + 1; $display("MISMATCH {c} v=%0d pdk,lib: %b %b", v, {show}); end')
        body.append('end')
    else:
        if set(ins) != {'CLK', 'D', 'RESET_B'} or outs != ['Q']:
            sys.exit(f'unexpected sequential cell {c}: {ins} -> {outs}')
        body.append(f'{c}_CLK = 0; {c}_D = 0; {c}_RESET_B = 0; #2; {c}_RESET_B = 1; #2;')
        body.append(f'if ({bad}) begin errors = errors + 1; $display("MISMATCH {c} after reset"); end')
        for k in range(2000):
            d, r = rnd.randint(0, 1), 0 if rnd.random() < 0.05 else 1
            body.append(f'{c}_D = {d}; {c}_RESET_B = {r}; #1; {c}_CLK = 1; #1; {c}_CLK = 0; #1; checked = checked + 1;')
            body.append(f'if ({bad}) begin errors = errors + 1; $display("MISMATCH {c} step {k}: %b %b", {show}); end')
tb = ['`timescale 1ns/10ps', 'module cellcheck_tb;', 'integer errors = 0, checked = 0, v;'] + decl
tb += ['initial begin'] + ['  ' + b for b in body]
tb += ['  if (errors == 0) $display("CELLCHECK PASS: %0d vectors over all used cell types", checked);',
       '  else $display("CELLCHECK FAIL: %0d mismatches", errors);', '  $finish;', 'end', 'endmodule']
open(out, 'w').write('\n'.join(tb) + '\n')
PY
iverilog -g2012 -o "$OUT/cellcheck.vvp" -s cellcheck_tb "$UDP_V" "$CELLS_V" "$OUT/liberty_models_pfx.v" "$OUT/cellcheck_tb.v"
vvp -n "$OUT/cellcheck.vvp" | tee "$OUT/cellcheck.log" | grep -v '\$finish'
grep -q 'CELLCHECK PASS' "$OUT/cellcheck.log" || { echo "FAIL: Liberty and Verilog cell models disagree" >&2; exit 1; }

# ---------------------------------------------------------------------------
# equiv <gate netlist> <log>: runs (a) the reset lemma and (b) the induction in one Yosys
# session. Writes <log>.reset_status and <log>.status (equiv_status reports).
equiv() {
  local gate="$1" log="$2"
  local t0=$SECONDS rc=0
  rm -f "$log" "$log".*_stat "$log".*status
  cat > "$log.ys" <<EOF
read_verilog -sv $SRCS
hierarchy -check -top tt_um_plumb
proc
flatten
memory -nomap -nordff
memory_map
opt -fast
select -assert-none t:\$dlatch t:\$adff t:\$adffe t:\$aldff t:\$dffsr t:\$mem t:\$mem_v2
tee -q -o $log.gold_stat stat -width
splitnets
rename -top gold
design -stash gold

read_liberty -ignore_miss_func $LIB
read_verilog $gate
hierarchy -check -top tt_um_plumb
flatten
opt -fast
select -assert-none t:\$_DFF_PP0_ t:\$_DFF_PN0_ t:\$_DLATCH_* t:\$_SR_* t:\$_DFFSR_*
tee -q -o $log.gate_stat stat
splitnets
rename -top gate
design -stash gate

design -copy-from gold -as gold gold
design -copy-from gate -as gate gate
delete -port gold/rst_n gate/rst_n
cd gold
connect -set rst_n 1'b0
cd ..
cd gate
connect -set rst_n 1'b0
cd ..
opt -fast gold gate
equiv_make gold gate equiv
hierarchy -top equiv
equiv_simple -seq 2
tee -q -o $log.reset_status equiv_status
equiv_status -assert
design -reset

design -copy-from gold -as gold gold
design -copy-from gate -as gate gate
equiv_make gold gate equiv
hierarchy -top equiv
equiv_induct -seq 1
tee -q -o $log.status equiv_status
equiv_status -assert
EOF
  yosys -l "$log" -q -s "$log.ys" >/dev/null 2>&1 || rc=$?
  echo $((SECONDS - t0)) > "$log.secs"
  return $rc
}

summary() { # <status file>
  grep -oE 'Of those cells [0-9]+ are proven and [0-9]+ are unproven' "$1" 2>/dev/null || echo "not reached"
}

echo "=== [2/3] Yosys equivalence: src/*.sv === routed netlist ==="
if equiv "$GATE" "$OUT/equiv.log"; then
  gold_ff=$(grep -oE '[0-9]+ +\$[a-z]*dff[a-z]*_[0-9]+' "$OUT/equiv.log.gold_stat" | awk '{n = split($2, a, "_"); s += $1 * a[n]} END {print s}')
  gate_ff=$(grep -oE '[0-9]+ +\$_DFF_P_' "$OUT/equiv.log.gate_stat" | awk '{print $1}')
  echo "  register bits: src $gold_ff, routed netlist $gate_ff (after merging duplicated flops)"
  echo "  (a) reset lemma: $(summary "$OUT/equiv.log.reset_status")"
  echo "  (b) induction:   $(summary "$OUT/equiv.log.status")"
  echo "PASS: src/*.sv === routed netlist, 0 unproven points ($(cat "$OUT/equiv.log.secs")s)"
else
  echo "  (a) reset lemma: $(summary "$OUT/equiv.log.reset_status")"
  echo "  (b) induction:   $(summary "$OUT/equiv.log.status")"
  grep -hE 'Unproven' "$OUT/equiv.log.reset_status" "$OUT/equiv.log.status" 2>/dev/null | head -40 || true
  grep -E 'ERROR' "$OUT/equiv.log" || true
  echo "FAIL: routed netlist NOT proven equivalent; see $OUT/equiv.log" >&2
  exit 1
fi

# ---------------------------------------------------------------------------
if [ "$RUN_MUTANTS" = 1 ]; then
  echo "=== [3/3] Negative control: single-gate mutants of the routed netlist must FAIL ==="
  # Occurrence numbers are arbitrary but fixed, so the run is reproducible.
  MUTANTS="nand2-to-nor2:900 a21oi-to-o21ai:640 mux2-swap-data:200 nand3-to-nor3:3000"
  for m in $MUTANTS; do
    kind="${m%%:*}"; k="${m##*:}"
    python3 -I - "$GATE" "$OUT/mutant_${kind}.v" "$kind" "$k" > "$OUT/mutant_${kind}.desc" <<'PY'
import sys
src, dst, kind, k = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
lines = open(src).read().split('\n')
old, new = {'nand2-to-nor2': ('sg13cmos5l_nand2_1', 'sg13cmos5l_nor2_1'),
            'a21oi-to-o21ai': ('sg13cmos5l_a21oi_1', 'sg13cmos5l_o21ai_1'),
            'nand3-to-nor3': ('sg13cmos5l_nand3_1', 'sg13cmos5l_nor3_1'),
            'mux2-swap-data': ('sg13cmos5l_mux2_1', None)}[kind]
seen = 0
for i, l in enumerate(lines):
    if l.startswith(' ' + old + ' '):
        seen += 1
        if seen == k:
            if new:
                lines[i] = l.replace(old, new, 1)
            else:  # swap the A0/A1 data inputs of one mux
                j = i
                while True:
                    lines[j] = lines[j].replace('.A0(', '.@@(').replace('.A1(', '.A0(').replace('.@@(', '.A1(')
                    if lines[j].rstrip().endswith(');'):
                        break
                    j += 1
            print(f'{kind}: instance {l.split()[1]} (#{k} {old}, netlist line {i + 1})')
            break
else:
    sys.exit(f'occurrence {k} of {old} not found')
open(dst, 'w').write('\n'.join(lines))
PY
    cmp -s "$GATE" "$OUT/mutant_${kind}.v" && { echo "FAIL: mutant $kind is identical to the netlist" >&2; exit 1; }
  done
  # The mutants are independent: run them in parallel (each needs ~3 GB of RAM).
  pids=()
  for m in $MUTANTS; do
    kind="${m%%:*}"
    equiv "$OUT/mutant_${kind}.v" "$OUT/mutant_${kind}.log" & pids+=($!)
  done
  rcs=()
  for p in "${pids[@]}"; do rc=0; wait "$p" || rc=$?; rcs+=($rc); done
  survived=0; i=0
  for m in $MUTANTS; do
    kind="${m%%:*}"; rc=${rcs[$i]}; i=$((i + 1))
    log="$OUT/mutant_${kind}.log"
    desc=$(cat "$OUT/mutant_${kind}.desc")
    if [ "$rc" = 0 ]; then
      echo "  SURVIVED (BAD): $desc"
      survived=$((survived + 1))
      continue
    fi
    a=$(summary "$log.reset_status"); b=$(summary "$log.status")
    if ! echo "$a $b" | grep -qE 'and [1-9][0-9]* are unproven'; then
      echo "FAIL: mutant run for $kind died before reporting unproven points; see $log" >&2
      exit 1
    fi
    echo "  KILLED: $desc"
    echo "          (a) reset lemma: $a; (b) induction: $b ($(cat "$log.secs")s)"
  done
  if [ "$survived" -ne 0 ]; then
    echo "FAIL: $survived mutant(s) passed the equivalence check" >&2
    exit 1
  fi
  echo "PASS: every planted single-gate mutant is rejected"
fi
