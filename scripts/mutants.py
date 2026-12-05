#!/usr/bin/env python3
"""Mutation testing for Plumb's RTL.

Plants one bug at a time in src/*.sv, runs the cocotb suite (Verilator, in
lockstep with the Lean golden model) and reports which bugs no test catches.

A mutant is
  killed    if any test fails or the simulation times out,
  survived  if all tests pass (and, with --fuzz, the random-program fuzzer finds nothing),
  invalid   if Verilator does not compile it.

`classify` then splits the survivors into equivalent mutants (no input sequence from
reset can tell them apart from src/), test gaps (a distinguishing input sequence from
reset, checked in cocotb against the Lean model) and unknown (see the comment above
SUBMODULES).

Usage:
  scripts/mutants.py list                 # count candidate sites per operator
  scripts/mutants.py run [-n N] [-j J] [--seed S] [--ids 3,17] [--fuzz CYCLES]
  scripts/mutants.py classify [-j J] [--depth D] [--ids 3,17] [--witness FILTER]
                                          # formally classify survivors: equivalent / gap / unknown
  scripts/mutants.py report               # summarise build/mutants/results.json

Sites are enumerated deterministically, so a mutant id always names the same
bug for a given src/. The sample is drawn with --seed and stratified by file.
MUTANTS_OUT moves build/mutants elsewhere.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import json
import os
import random
import re
import shutil
import subprocess
import sys
import time
import xml.etree.ElementTree as ET
from dataclasses import asdict, dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
OUT = Path(os.environ.get("MUTANTS_OUT", ROOT / "build" / "mutants")).resolve()
FILES = [
    "PlumbPinXbar.sv",
    "PlumbEventXbar.sv",
    "PlumbCodecStep.sv",
    "PlumbRxFifo.sv",
    "PlumbEthTxStep.sv",
    "PlumbLaneStep.sv",
    "PlumbVerifier.sv",
    "PlumbCore.sv",
    "tt_um_plumb.sv",
]
# older trees (before the 10BASE-T serializer) lack some files; ids then match those trees
FILES = [f for f in FILES if (SRC / f).exists()]

LIT = re.compile(r"(\d+)'d(\d+)")
# (operator name, regex, replacement function)
OPERATORS = [
    ("eq->ne", re.compile(r"\) == \("), lambda m: ") != ("),
    ("ne->eq", re.compile(r"\) != \("), lambda m: ") == ("),
    ("add->sub", re.compile(r"\) \+ \("), lambda m: ") - ("),
    ("sub->add", re.compile(r"\) - \("), lambda m: ") + ("),
    ("xor->or", re.compile(r"\) \^ \("), lambda m: ") | ("),
    ("and->or", re.compile(r"\) & \("), lambda m: ") | ("),
    ("or->and", re.compile(r"\) \| \("), lambda m: ") & ("),
    ("drop-not", re.compile(r"~\("), lambda m: "("),
    ("const-lsb", LIT, lambda m: f"{m.group(1)}'d{int(m.group(2)) ^ 1}"),
]


@dataclass
class Site:
    id: int
    file: str
    line: int  # 1-based
    col: int  # 0-based
    op: str
    old: str
    new: str


def mutable_lines(text: str):
    """Yield (lineno, line) for lines that carry logic, skipping declarations,
    formal-only code and loop bookkeeping."""
    depth_formal = 0
    for i, line in enumerate(text.splitlines(), 1):
        s = line.strip()
        if s.startswith("`ifdef FORMAL"):
            depth_formal += 1
            continue
        if depth_formal:
            if s.startswith("`endif"):
                depth_formal -= 1
            continue
        if s.startswith(("//", "/*", "logic", "input", "output", "wire", "reg")):
            continue
        if "for (int" in s:
            continue
        if not ("assign" in s or "<=" in s or "if (" in s):
            continue
        yield i, line


def enumerate_sites() -> list[Site]:
    sites: list[Site] = []
    for f in FILES:
        text = (SRC / f).read_text()
        for ln, line in mutable_lines(text):
            for name, rx, fn in OPERATORS:
                for m in rx.finditer(line):
                    new = fn(m)
                    if new == m.group(0):
                        continue
                    sites.append(Site(len(sites), f, ln, m.start(), name, m.group(0), new))
    return sites


def apply(site: Site, dst: Path) -> None:
    dst.mkdir(parents=True, exist_ok=True)
    for f in FILES:
        shutil.copy(SRC / f, dst / f)
    for extra in SRC.glob("*.vh"):
        shutil.copy(extra, dst / extra.name)
    p = dst / site.file
    lines = p.read_text().splitlines(keepends=True)
    l = lines[site.line - 1]
    assert l[site.col : site.col + len(site.old)] == site.old, site
    lines[site.line - 1] = l[: site.col] + site.new + l[site.col + len(site.old) :]
    p.write_text("".join(lines))


def run_fuzz(work: Path, cycles: int, timeout: int) -> tuple[bool, str]:
    """Run the random-program fuzzer (Verilator vs Lean golden) on the mutated src/.
    Returns (killed, reason)."""
    env = dict(os.environ, SRC_DIR=str(work / "src"), FUZZ_BUILD=str(work / "fuzz"))
    try:
        p = subprocess.run(["bash", str(ROOT / "test" / "run_fuzz_100k.sh"), str(cycles)], cwd=ROOT,
                           env=env, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return True, "fuzz timeout"
    out = p.stdout + p.stderr
    (work / "fuzz.log").write_text(out)
    if p.returncode != 0 or "ZERO lockstep divergences" not in out:
        return True, "fuzz_100k"
    return False, ""


def run_one(site: Site, timeout: int, keep: bool, fuzz: int = 0) -> dict:
    work = OUT / "work" / f"m{site.id:05d}"
    shutil.rmtree(work, ignore_errors=True)
    apply(site, work / "src")
    results = work / "results.xml"
    cmd = [
        "make", "-s", "-C", str(ROOT / "test"), "SIM=verilator",
        f"SRC_DIR={work / 'src'}",
        f"SIM_BUILD={work / 'build'}",
        f"COCOTB_RESULTS_FILE={results}",
    ]
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        log = p.stdout + p.stderr
        timed_out = False
    except subprocess.TimeoutExpired as e:
        log = (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        timed_out = True
    dt = round(time.time() - t0, 1)
    (work / "log.txt").write_text(log)

    failed: list[str] = []
    ran = 0
    if results.exists():
        for tc in ET.parse(results).getroot().iter("testcase"):
            ran += 1
            if tc.find("failure") is not None or tc.find("error") is not None:
                failed.append(tc.get("name"))
    if timed_out:
        status = "killed"
        reason = "timeout"
    elif ran == 0:
        status = "invalid"
        reason = "no tests ran (compile error?)"
    elif failed:
        status = "killed"
        reason = ",".join(failed)
    else:
        status = "survived"
        reason = ""
        if fuzz:
            killed, why = run_fuzz(work, fuzz, timeout)
            if killed:
                status, reason = "killed", why
    if not keep and status != "survived":
        shutil.rmtree(work, ignore_errors=True)
    else:
        shutil.rmtree(work / "build", ignore_errors=True)
    return {**asdict(site), "status": status, "reason": reason, "tests_ran": ran, "seconds": dt}


# ---------------------------------------------------------------------------
# classify: decide formally whether a surviving mutant is equivalent to src/.
#
#  1. comb     Every module except PlumbCore is combinational: a SAT miter of the original
#              and the mutated module over all inputs. UNSAT => equivalent.
#  2. witness  (--witness FILTER) the cocotb tests matching FILTER run on src/ and on the
#              mutant. Passing on src/ and failing on the mutant is a concrete input
#              sequence from reset that tells them apart, checked against Lean: a gap that
#              those tests close.
#  3. seqmod   Step modules only (codec, FIFO, lane, serializer): the module and its state
#              register alone, original and mutant side by side, every input free, the
#              state bits PlumbCore reads compared every cycle. abc pdr proves it (=>
#              equivalent) or not (decides nothing). See seqmod().
#  4. bmc      Chip-level miter of PlumbCore (original) and PlumbCore (mutant) with shared
#              inputs, asserting uo_out/uio_out/uio_oe equal. The first cycle is a reset that
#              loads the same arbitrary IMEM, lane enables, crossbars, readback lane, stream
#              flag, serializer configuration and host RX FIFO contents into both copies: any
#              state the SPI loader can reach after reset. `sat -seq DEPTH` then searches
#              every input sequence. A counterexample is replayed from a real reset (SPI
#              load included) by test/test_replay.py in lockstep with the Lean golden model:
#              it must pass on src/ and fail on the mutant.
#  5. induct   No counterexample: equiv_make pairs every register bit of the two chips by
#              name and equiv_induct is iterated down to the largest set of pairs that is
#              inductive (failing pairs are unpaired and the proof is redone). If the output
#              pins stay in that set, the mutant is equivalent from reset for every input.
#
#  equivalent  comb, seqmod or induct proved it
#  gap         a counterexample from reset (bmc + replay, or a witness test): the run's
#              tests miss a real behaviour
#  unknown     none of the above decided it
# ---------------------------------------------------------------------------
SUBMODULES = [m for m in ("PlumbPinXbar", "PlumbEventXbar", "PlumbCodecStep", "PlumbRxFifo", "PlumbEthTxStep",
                           "PlumbLaneStep", "PlumbVerifier", "PlumbCore") if f"{m}.sv" in FILES]
CLS = OUT / "classify"
OUTPUT_PORTS = ("uo_out", "uio_out", "uio_oe")

FV_PORTS = """  input  logic [4095:0] fv_imem,
  input  logic [3:0] fv_lane_en,
  input  logic [63:0] fv_in_sel,
  input  logic [63:0] fv_out_sel,
  input  logic [1:0] fv_rb,
  input  logic fv_stream,
  input  logic [155:0] fv_fifo,
  input  logic [17:0] fv_eth,
"""

FV_MITER = """
module fv_miter (input logic clock, input logic reset, input logic [7:0] ui_in, input logic [7:0] uio_in,
  input logic [4095:0] fv_imem, input logic [3:0] fv_lane_en, input logic [63:0] fv_in_sel,
  input logic [63:0] fv_out_sel, input logic [1:0] fv_rb, input logic fv_stream, input logic [155:0] fv_fifo,
  input logic [17:0] fv_eth);
  logic [7:0] g_uo, g_uio, g_oe, m_uo, m_uio, m_oe;
  PlumbCore_g g (.clock(clock), .reset(reset), .fv_imem(fv_imem), .fv_lane_en(fv_lane_en),
    .fv_in_sel(fv_in_sel), .fv_out_sel(fv_out_sel), .fv_rb(fv_rb), .fv_stream(fv_stream),
    .fv_fifo(fv_fifo), .fv_eth(fv_eth), .ui_in(ui_in), .uio_in(uio_in), .uo_out(g_uo), .uio_out(g_uio), .uio_oe(g_oe));
  PlumbCore_m m (.clock(clock), .reset(reset), .fv_imem(fv_imem), .fv_lane_en(fv_lane_en),
    .fv_in_sel(fv_in_sel), .fv_out_sel(fv_out_sel), .fv_rb(fv_rb), .fv_stream(fv_stream),
    .fv_fifo(fv_fifo), .fv_eth(fv_eth), .ui_in(ui_in), .uio_in(uio_in), .uo_out(m_uo), .uio_out(m_uio), .uio_oe(m_oe));
  logic init = 1'b1;
  always_ff @(posedge clock) init <= 1'b0;
  // FIFO states that pushes after reset reach: rd = 0, wr = count, count <= 4, unused slots 0.
  function automatic logic fifo_ok(input logic [38:0] f);
    fifo_ok = (f[38:36] <= 3'd4) && (f[33:32] == 2'd0) && (f[35:34] == f[37:36]) &&
              ((f[31:0] >> {f[38:36], 3'b000}) == 32'd0);
  endfunction
  always_comb begin
    assume (reset == init);
    assume (fifo_ok(fv_fifo[38:0]) && fifo_ok(fv_fifo[77:39]) && fifo_ok(fv_fifo[116:78]) &&
            fifo_ok(fv_fifo[155:117]));
    if (!init) assert (g_uo == m_uo && g_uio == m_uio && g_oe == m_oe);
  end
endmodule
"""


def formal_copy(src: Path, dst: Path, sfx: str) -> None:
    """Copy PlumbCore and its submodules with module names suffixed by `sfx`. The reset
    branch loads the configuration registers and the FIFOs from fv_* ports."""
    dst.mkdir(parents=True, exist_ok=True)
    for m in SUBMODULES:
        t = (src / f"{m}.sv").read_text()
        for n in SUBMODULES:
            t = re.sub(r"\b%s\b" % n, n + sfx, t)
        if m == "PlumbCore":
            t = t.replace("  input  logic reset,\n", "  input  logic reset,\n" + FV_PORTS, 1)
            reps = [(f"imem{k}[_im] <= 16'd0;", f"imem{k}[_im] <= fv_imem[{k * 1024} + _im * 16 +: 16];")
                    for k in range(4)]
            reps += [("      in_sel64 <= 64'd18364758544493064720;", "      in_sel64 <= fv_in_sel;"),
                     ("      out_sel64 <= 64'd18364758544493064720;", "      out_sel64 <= fv_out_sel;"),
                     ("      lane_en <= 4'd0;", "      lane_en <= fv_lane_en;"),
                     ("      rb_lane <= 2'd0;", "      rb_lane <= fv_rb;"),
                     ("      stream_en <= 1'b0;", "      stream_en <= fv_stream;")]
            reps += [(f"      fifo{k}_st <= 39'd0;", f"      fifo{k}_st <= fv_fifo[{k * 39} +: 39];")
                     for k in range(4)]
            # the serializer state a 0x9 command leaves: configuration in [17:0], frame state 0
            reps += [("      eth_st <= 83'd0;", "      eth_st <= {65'd0, fv_eth};")]
            # the load-time checker's debug override is on, so any loaded program may run
            # (test_replay.py sends 0xA before enabling the lanes)
            reps += [("      bypass <= 1'b0;", "      bypass <= 1'b1;")]
            for a, b in reps:
                # a mutant of one of these reset constants keeps its own (mutated) value
                t = t.replace(a, b)
        (dst / f"{m}.sv").write_text(t)


def yosys(script: str, path: Path, timeout: int) -> tuple[int | None, str]:
    path.parent.mkdir(parents=True, exist_ok=True)
    ys, log = path.with_suffix(".ys"), path.with_suffix(".log")
    ys.write_text(script)
    try:
        rc = subprocess.run(["yosys", "-q", "-l", str(log), "-s", str(ys)], capture_output=True, text=True,
                            timeout=timeout, cwd=path.parent).returncode
    except subprocess.TimeoutExpired:
        rc = None
    return rc, log.read_text() if log.exists() else ""


def sat_values(log: str) -> dict[int, dict[str, int]]:
    """Parse a `sat -show-*` table into {step: {signal: value}} (step 0 if combinational)."""
    vals: dict[int, dict[str, int]] = {}
    for line in log.splitlines():
        m = re.match(r"\s+(?:(\d+)\s+)?\\(\S+)\s+\S+\s+\S+\s+([01x]+)\s*$", line)
        if m:
            vals.setdefault(int(m.group(1) or 0), {})[m.group(2)] = int(m.group(3).replace("x", "0"), 2)
    return vals


OPNAMES = "NOP LDI ALU ADDI SETPIN SETOE OUTBIT INBIT WAITPIN JMP DJNZ WAITR EVTOUT WAITEVT CODEC HOST_IO".split()


def dis(w: int) -> str:
    return f"{w:04x} {OPNAMES[w >> 12]} rd={(w >> 10) & 3} rs={(w >> 8) & 3} imm={w & 255:02x}"


def comb_check(site: Site, msrc: Path, work: Path) -> tuple[str, str]:
    mod = site.file[:-3]
    if mod not in SUBMODULES[:-1]:
        return "sequential", ""
    load = "hierarchy -top {m}\nproc\nflatten\nopt_clean\nrename {m} {n}\ndesign -stash {n}\n"
    script = (f"read_verilog -sv {SRC / site.file}\n" + load.format(m=mod, n="gold") +
              f"read_verilog -sv {msrc / site.file}\n" + load.format(m=mod, n="gate") +
              "design -copy-from gold -as gold gold\ndesign -copy-from gate -as gate gate\n"
              "miter -equiv -flatten -make_assert -make_outputs gold gate miter\nhierarchy -top miter\n"
              "opt -fast\nsat -prove-asserts -verify -show-inputs -show-outputs miter\n")
    rc, log = yosys(script, work / "comb", 600)
    if rc == 0:
        return "equivalent", ""
    if "proof did fail" not in log:
        return "error", "yosys failed"
    v = sat_values(log).get(0, {})
    shown = [k for k in sorted(v) if k.startswith("in_") and k not in ("in_clock", "in_reset", "in_inst")]
    detail = ", ".join(f"{k[3:]}=0x{v[k]:x}" for k in shown)
    if "in_inst" in v:
        detail = f"inst {dis(v['in_inst'])}; {detail}"
    return "differs", detail


def module_ports(text: str) -> list[tuple[str, str, int]]:
    """(direction, name, width) for each port in a module header."""
    head = text[text.index("module"):text.index(");")]
    ports = []
    for m in re.finditer(r"(input|output)\s+logic\s*(?:\[(\d+):0\])?\s*(\w+)", head):
        ports.append((m.group(1), m.group(3), int(m.group(2) or 0) + 1))
    return ports


def seqmod(site: Site, msrc: Path, work: Path, timeout: int) -> str:
    """Sequential equivalence of one step module with its state register, outside the chip.

    PlumbCore keeps the state of PlumbCodecStep, PlumbRxFifo, PlumbLaneStep and PlumbEthTxStep
    in a register X that it only ever loads with the reset value, the module's next_state, or
    itself. The wrapper does the same for the original and the mutated module side by side,
    with every module input and the choice reset/step/hold left free, and asserts that the
    bits of X that PlumbCore reads (and every other module output) stay equal. The free inputs
    over-approximate what the chip can feed in, so a proof (abc pdr) means the mutant is
    equivalent at the pins. A failed proof decides nothing."""
    mod = site.file[:-3]
    core = (SRC / "PlumbCore.sv").read_text()
    regs = re.findall(r"\b%s u_\w+ \((.*?)\);" % mod, core, re.S)
    regs = [re.search(r"\.state_in\((\w+)\)", b).group(1) for b in regs if ".state_in(" in b]
    if not regs:
        return "n/a"
    reset_val = re.search(r"\b%s <= (\d+'d\d+);" % regs[0], core).group(1)
    for x in regs[1:]:
        if re.search(r"\b%s <= (\d+'d\d+);" % x, core).group(1) != reset_val:
            return "n/a"
    slices: set[tuple[int, int]] = set()
    for x in regs:
        names = [x] + re.findall(r"assign (_sl_\d+) = %s;" % x, core)
        for n in names:
            for a, b in re.findall(r"\b%s\[(\d+):(\d+)\]" % n, core):
                slices.add((int(a), int(b)))
    text = (SRC / site.file).read_text()
    ports = module_ports(text)
    width = next(w for d, n, w in ports if n == "state_in")
    ins = [(n, w) for d, n, w in ports if d == "input" and n not in ("clock", "reset", "state_in")]
    outs = [(n, w) for d, n, w in ports if d == "output" and n != "next_state"]
    decl = "".join(f"  input logic [{w - 1}:0] {n},\n" for n, w in ins)
    conn = "".join(f", .{n}({n})" for n, w in ins)
    wires = "".join(f"  logic [{w - 1}:0] g_{n}, m_{n};\n" for n, w in outs)
    oconn = lambda c: "".join(f", .{n}({c}_{n})" for n, w in outs)
    eqs = [f"sg[{a}:{b}] == sm[{a}:{b}]" for a, b in sorted(slices)] + [f"g_{n} == m_{n}" for n, w in outs]
    top = (f"module seq_top (input logic clock,\n{decl}  input logic do_reset, input logic do_hold);\n"
           f"  logic [{width - 1}:0] sg = {reset_val}, sm = {reset_val}, ng, nm;\n{wires}"
           f"  {mod}_g g (.clock(1'b0), .reset(1'b0), .state_in(sg), .next_state(ng){conn}{oconn('g')});\n"
           f"  {mod}_m m (.clock(1'b0), .reset(1'b0), .state_in(sm), .next_state(nm){conn}{oconn('m')});\n"
           f"  always_ff @(posedge clock) begin\n"
           f"    if (do_reset) begin sg <= {reset_val}; sm <= {reset_val}; end\n"
           f"    else if (!do_hold) begin sg <= ng; sm <= nm; end\n  end\n"
           f"  always_comb assert ({' && '.join(eqs) or '1'});\nendmodule\n")
    d = work / "seq"
    shutil.rmtree(d, ignore_errors=True)
    d.mkdir(parents=True)
    (d / "g.sv").write_text(re.sub(r"\bmodule %s\b" % mod, f"module {mod}_g", text))
    (d / "m.sv").write_text(re.sub(r"\bmodule %s\b" % mod, f"module {mod}_m", (msrc / site.file).read_text()))
    (d / "top.sv").write_text(top)
    (d / "seq.sby").write_text("[options]\nmode prove\n\n[engines]\nabc pdr\n\n[script]\n"
                               "read -formal -sv g.sv m.sv top.sv\nprep -top seq_top\nflatten\nopt -fast\n\n"
                               "[files]\ng.sv\nm.sv\ntop.sv\n")
    try:
        p = subprocess.run(["sby", "-f", "seq.sby"], cwd=d, capture_output=True, text=True, timeout=timeout)
        (d / "sby.log").write_text(p.stdout + p.stderr)
        out = p.stdout
    except subprocess.TimeoutExpired:
        return "timeout"
    if "DONE (PASS" in out:
        return "equivalent"
    if "DONE (FAIL" in out or "returned FAIL" in out:
        return "differs"
    return "error"


def bmc(msrc: Path, work: Path, depth: int, timeout: int) -> tuple[str, dict | None]:
    fv = work / "fv"
    shutil.rmtree(fv, ignore_errors=True)
    formal_copy(SRC, fv / "g", "_g")
    formal_copy(msrc, fv / "m", "_m")
    (fv / "fv_miter.sv").write_text(FV_MITER)
    files = " ".join(f"{d}/{m}.sv" for d in ("g", "m") for m in SUBMODULES)
    script = (f"read_verilog -sv {files}\nread_verilog -sv -formal fv_miter.sv\nprep -top fv_miter\nflatten\n"
              "memory_map\nopt -fast\nasync2sync\ndffunmap\n"
              f"sat -seq {depth} -prove-asserts -set-assumes -set-init-def -set-def-inputs -show-inputs "
              f"-timeout {timeout} fv_miter\n")
    rc, log = yosys(script, fv / "bmc", timeout + 600)
    if "model found: FAIL" in log:
        steps = sat_values(log)
        s1 = steps[min(steps)]
        imem, fifo = s1.get("fv_imem", 0), s1.get("fv_fifo", 0)
        return "cex", {
            "lane_en": s1.get("fv_lane_en", 0),
            "in_sel": s1.get("fv_in_sel", 0), "out_sel": s1.get("fv_out_sel", 0),
            "rb_lane": s1.get("fv_rb", 0), "stream_en": s1.get("fv_stream", 0), "eth": s1.get("fv_eth", 0),
            "fifo": [[(fifo >> (39 * k + 8 * i)) & 0xFF for i in range((fifo >> (39 * k + 36)) & 7)]
                     for k in range(4)],
            "imem": [[(imem >> (1024 * k + 16 * a)) & 0xFFFF for a in range(64)] for k in range(4)],
            "steps": [[steps[t].get("ui_in", 0), steps[t].get("uio_in", 0)] for t in sorted(steps)
                      if t > min(steps)],
        }
    if "no model found: SUCCESS" in log:
        return "none", None
    return ("timeout" if rc is None or "TIMEOUT" in log else "error"), None


def trace_text(tr: dict, n: int = 6) -> str:
    lines = [f"lane_en={tr['lane_en']:04b} rb_lane={tr['rb_lane']} stream_en={tr['stream_en']} "
             f"fifo={tr['fifo']}" + (f" eth_cfg=0x{tr['eth']:05x}" if tr.get("eth") else "")]
    if tr["in_sel"] != 0xFEDCBA9876543210 or tr["out_sel"] != 0xFEDCBA9876543210:
        lines.append(f"in_sel=0x{tr['in_sel']:016x} out_sel=0x{tr['out_sel']:016x}")
    for k in range(4):
        if tr["lane_en"] >> k & 1:
            lines.append(f"lane{k} imem[0..{n - 1}]: " + "; ".join(dis(w) for w in tr["imem"][k][:n]))
    lines.append("then (ui_in, uio_in) per cycle: " + " ".join(f"{a:02x}/{b:02x}" for a, b in tr["steps"]))
    return "\n".join(lines)


def replay(trace_file: Path, src_dir: Path, build: Path, timeout: int) -> str:
    """Run test/test_replay.py on src_dir: 'pass', 'fail' or 'error'."""
    return run_cocotb(src_dir, build, timeout, ["COCOTB_TEST_MODULES=test_replay"],
                      {"PLUMB_REPLAY": str(trace_file)})


def run_cocotb(src_dir: Path, build: Path, timeout: int, args: list[str], env: dict | None = None) -> str:
    """Run cocotb (Verilator, Lean lockstep) on src_dir: 'pass', 'fail' or 'error'."""
    results = build / "results.xml"
    build.mkdir(parents=True, exist_ok=True)
    results.unlink(missing_ok=True)
    cmd = ["make", "-s", "-C", str(ROOT / "test"), "SIM=verilator", f"SRC_DIR={src_dir}",
           f"SIM_BUILD={build / 'sim'}", f"COCOTB_RESULTS_FILE={results}", *args]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout,
                           env=dict(os.environ, **(env or {})))
        (build / "log.txt").write_text(p.stdout + p.stderr)
    except subprocess.TimeoutExpired:
        return "error"
    if not results.exists():
        return "error"
    tcs = list(ET.parse(results).getroot().iter("testcase"))
    if not tcs:
        return "error"
    return "fail" if any(tc.find("failure") is not None or tc.find("error") is not None for tc in tcs) else "pass"


def induct(msrc: Path, work: Path, rounds: int, timeout: int) -> tuple[str, str]:
    """Iterate equiv_induct down to the largest inductive set of register-pair equalities."""
    load = ("read_verilog -sv {files}\nhierarchy -check -top tt_um_plumb\nproc\nflatten\nmemory -nomap\n"
            "memory_map\nopt -fast\nrename -hide w:*_sl_* w:u_core.u_*\nopt_clean -purge\nsplitnets\n"
            "rename -top {n}\ndesign -stash {n}\n")
    black = work / "induct_blacklist.txt"
    unpaired: set[str] = set()
    for r in range(rounds):
        black.write_text("".join(f"{w}\n" for w in sorted(unpaired)))
        script = (load.format(files=" ".join(str(SRC / f) for f in FILES), n="gold") +
                  load.format(files=" ".join(str(msrc / f) for f in FILES), n="gate") +
                  "design -copy-from gold -as gold gold\ndesign -copy-from gate -as gate gate\n"
                  f"equiv_make -blacklist {black} gold gate equiv\nhierarchy -top equiv\n"
                  "equiv_induct -seq 1\nequiv_status\n")
        rc, log = yosys(script, work / f"induct{r}", timeout)
        if rc is None:
            return "timeout", f"round {r}"
        m = re.search(r"Of those cells (\d+) are proven and (\d+) are unproven", log)
        if not m:
            return "error", f"round {r}: no equiv_status"
        failed = set(re.findall(r"Unproven \$equiv \S+ \\(\S+?)_gold ", log))
        if not failed:
            outs = sorted(u for u in unpaired if u.split("[")[0] in OUTPUT_PORTS)
            if outs:
                return "unproven", "outputs not inductive: " + ", ".join(outs[:4])
            return "equivalent", (f"{m.group(1)} register/output pairs inductive after {r + 1} round(s); "
                                  f"unpaired: {', '.join(sorted(unpaired)) or 'none'}")
        if failed <= unpaired:
            return "error", f"round {r}: blacklist had no effect"
        unpaired |= failed
        if any(u.split("[")[0] in OUTPUT_PORTS for u in failed):
            return "unproven", "outputs not inductive: " + ", ".join(sorted(failed)[:4])
    return "unproven", f"no fixpoint after {rounds} rounds"


def classify_one(r: dict, sites: list[Site], depth: int, timeout: int, rounds: int,
                 witness: str = "") -> dict:
    site = sites[r["id"]]
    work = CLS / f"m{site.id:05d}"
    shutil.rmtree(work, ignore_errors=True)
    msrc = work / "src"
    apply(site, msrc)
    t0 = time.time()
    out = {"class": "unknown", "method": "", "detail": ""}
    wit = None
    c, detail = comb_check(site, msrc, work)
    if c == "equivalent":
        out.update({"class": "equivalent", "method": "comb"})
    else:
        out["comb"] = detail
        # A directed test that passes on src/ and fails on the mutant is a concrete input
        # sequence from reset, checked against Lean on every cycle: a gap the suite has since closed.
        if witness:
            args = [f"COCOTB_TEST_FILTER={witness}", "TESTCASE="]
            wo = run_cocotb(SRC, work / "witness_orig", timeout, args)
            wm = run_cocotb(msrc, work / "witness_mut", timeout, args)
            if (wo, wm) == ("pass", "fail"):
                wit = f"tests {witness}: src pass, mutant fail"
                out.update({"class": "gap", "method": "test", "detail": wit})
        if wit is None and site.file != "PlumbCore.sv" and seqmod(site, msrc, work, timeout) == "equivalent":
            out.update({"class": "equivalent", "method": "seqmod"})
            c = "equivalent"
    if c != "equivalent" and wit is None:
        b, tr = bmc(msrc, work, depth, timeout)
        if b == "cex":
            tf = work / "trace.json"
            tf.write_text(json.dumps(tr))
            orig = replay(tf, SRC, work / "replay_orig", timeout)
            mut = replay(tf, msrc, work / "replay_mut", timeout)
            confirmed = (orig, mut) == ("pass", "fail")
            out.update({"class": "gap" if confirmed else "unknown", "method": "bmc",
                        "detail": trace_text(tr), "replay": f"src {orig}, mutant {mut}"})
        else:
            i, why = induct(msrc, work, rounds, timeout)
            out.update({"class": "equivalent" if i == "equivalent" else "unknown",
                        "method": "induct" if i == "equivalent" else f"bmc {b} (depth {depth}), induct {i}",
                        "detail": why})
    out["classify_seconds"] = round(time.time() - t0, 1)
    for d in ("replay_orig", "replay_mut", "witness_orig", "witness_mut"):
        shutil.rmtree(work / d / "sim", ignore_errors=True)
    return out


def cmd_classify(a):
    res = load_results()
    sites = enumerate_sites()
    if a.ids:
        want = {int(i) for i in a.ids.split(",")}
        todo = [r for r in res.values() if r["id"] in want and r["status"] == "survived"]
    else:
        todo = [r for r in res.values() if r["status"] == "survived" and (a.rerun or "class" not in r)]
    print(f"classifying {len(todo)} survivors with {a.j} jobs (bmc depth {a.depth})", flush=True)
    with cf.ThreadPoolExecutor(a.j) as ex:
        futs = {ex.submit(classify_one, r, sites, a.depth, a.timeout, a.rounds, a.witness): r for r in todo}
        for i, fu in enumerate(cf.as_completed(futs), 1):
            r = futs[fu]
            r.update(fu.result())
            save_results(res)
            print(f"[{i}/{len(todo)}] m{r['id']:05d} {r['file']}:{r['line']} {r['class']:10s} {r['method']} "
                  f"({r['classify_seconds']}s)", flush=True)
    cmd_report(a)


def sample(sites: list[Site], n: int, seed: int) -> list[Site]:
    if n >= len(sites):
        return sites
    rng = random.Random(seed)
    by_file: dict[str, list[Site]] = {}
    for s in sites:
        by_file.setdefault(s.file, []).append(s)
    # proportional allocation, at least min(3, available) per file
    picks: list[Site] = []
    for f, ss in by_file.items():
        k = max(min(3, len(ss)), round(n * len(ss) / len(sites)))
        picks += rng.sample(ss, min(k, len(ss)))
    rng.shuffle(picks)
    return sorted(picks[:n], key=lambda s: s.id)


def load_results() -> dict[int, dict]:
    p = OUT / "results.json"
    if not p.exists():
        return {}
    return {r["id"]: r for r in json.loads(p.read_text())}


def save_results(res: dict[int, dict]) -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "results.json").write_text(json.dumps(sorted(res.values(), key=lambda r: r["id"]), indent=1))


def cmd_list(_):
    sites = enumerate_sites()
    from collections import Counter
    c = Counter((s.file, s.op) for s in sites)
    for (f, op), k in sorted(c.items()):
        print(f"{f:22s} {op:10s} {k:6d}")
    print(f"total {len(sites)}")


def cmd_run(a):
    golden = ROOT / ".lake" / "build" / "bin" / "plumb-golden"
    if not golden.exists():
        sys.exit("plumb-golden missing: run `make lean` first")
    sites = enumerate_sites()
    if a.ids:
        chosen = [sites[int(i)] for i in a.ids.split(",")]
    else:
        chosen = sample(sites, a.n, a.seed)
    res = load_results()
    todo = [s for s in chosen if a.rerun or s.id not in res]
    print(f"{len(sites)} sites; {len(chosen)} chosen; {len(todo)} to run with {a.j} jobs", flush=True)
    done = 0
    with cf.ThreadPoolExecutor(a.j) as ex:
        futs = {ex.submit(run_one, s, a.timeout, a.keep, a.fuzz): s for s in todo}
        for fu in cf.as_completed(futs):
            r = fu.result()
            res[r["id"]] = r
            done += 1
            save_results(res)
            print(f"[{done}/{len(todo)}] m{r['id']:05d} {r['file']}:{r['line']} {r['op']:9s} "
                  f"{r['status']:8s} {r['seconds']:6.1f}s {r['reason'][:60]}", flush=True)
    cmd_report(a)


def cmd_report(_):
    res = list(load_results().values())
    if not res:
        sys.exit("no results")
    from collections import Counter
    by = Counter(r["status"] for r in res)
    valid = by["killed"] + by["survived"]
    lines = ["# Plumb RTL mutation results", ""]
    lines.append(f"Mutants run: {len(res)} · killed {by['killed']} · survived {by['survived']} · "
                 f"invalid (did not compile) {by['invalid']}")
    if valid:
        lines.append(f"Kill rate over valid mutants: {by['killed']}/{valid} = {100 * by['killed'] / valid:.1f}%")
    cls = Counter(r.get("class", "unclassified") for r in res if r["status"] == "survived")
    if by["survived"]:
        lines.append(f"Survivors: equivalent {cls['equivalent']} · gap {cls['gap']} · unknown {cls['unknown']} · "
                     f"unclassified {cls['unclassified']}")
        nonequiv = valid - cls["equivalent"]
        if nonequiv:
            lines.append(f"Score over non-equivalent mutants: {by['killed']}/{nonequiv} = "
                         f"{100 * by['killed'] / nonequiv:.1f}%")
    lines += ["", "| File | Killed | Survived | Invalid |", "|---|---:|---:|---:|"]
    for f in FILES:
        rs = [r for r in res if r["file"] == f]
        if rs:
            c = Counter(r["status"] for r in rs)
            lines.append(f"| `{f}` | {c['killed']} | {c['survived']} | {c['invalid']} |")
    lines += ["", "| Operator | Killed | Survived |", "|---|---:|---:|"]
    for op, *_ in OPERATORS:
        rs = [r for r in res if r["op"] == op]
        if rs:
            c = Counter(r["status"] for r in rs)
            lines.append(f"| `{op}` | {c['killed']} | {c['survived']} |")
    surv = sorted((r for r in res if r["status"] == "survived"), key=lambda r: r["id"])
    if surv:
        lines += ["", "## Survivors", "", "| Id | Site | Change | Class | Method |", "|---|---|---|---|---|"]
        for r in surv:
            lines.append(f"| m{r['id']:05d} | `{r['file']}:{r['line']}` | `{r['old']}` → `{r['new']}` | "
                         f"{r.get('class', '')} | {r.get('method', '')} |")
        for r in surv:
            if r.get("detail") or r.get("comb"):
                lines += ["", f"### m{r['id']:05d} ({r.get('class', '')})", "", "```"]
                if r.get("comb"):
                    lines.append(f"module-level difference: {r['comb']}")
                if r.get("detail"):
                    lines.append(r["detail"])
                if r.get("replay"):
                    lines.append(f"replay from reset: {r['replay']}")
                lines.append("```")
    kills = Counter(t for r in res if r["status"] == "killed" for t in r["reason"].split(",") if t)
    if kills:
        lines += ["", "## Tests that killed mutants", "", "| Test | Mutants failed |", "|---|---:|"]
        for t, k in kills.most_common():
            lines.append(f"| `{t}` | {k} |")
    text = "\n".join(lines) + "\n"
    (OUT / "report.md").write_text(text)
    print(text)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("list").set_defaults(fn=cmd_list)
    r = sub.add_parser("run")
    r.add_argument("-n", type=int, default=100, help="mutants to sample (default 100)")
    r.add_argument("-j", type=int, default=max(1, (os.cpu_count() or 2) // 4), help="parallel jobs")
    r.add_argument("--seed", type=int, default=1)
    r.add_argument("--ids", help="comma-separated mutant ids instead of a sample")
    r.add_argument("--timeout", type=int, default=900, help="seconds per mutant")
    r.add_argument("--rerun", action="store_true", help="rerun mutants already in results.json")
    r.add_argument("--keep", action="store_true", help="keep work dirs of killed mutants")
    r.add_argument("--fuzz", type=int, default=0, metavar="CYCLES",
                   help="also run the random-program fuzzer for CYCLES cycles on mutants the suite misses")
    r.set_defaults(fn=cmd_run)
    c = sub.add_parser("classify")
    c.add_argument("-j", type=int, default=4, help="parallel jobs (each Yosys run needs up to ~8 GB)")
    c.add_argument("--ids", help="comma-separated mutant ids (default: all unclassified survivors)")
    c.add_argument("--depth", type=int, default=6, help="bounded model check depth in cycles (default 6)")
    c.add_argument("--rounds", type=int, default=12, help="maximum equiv_induct rounds (default 12)")
    c.add_argument("--timeout", type=int, default=900, help="seconds per SAT run (bmc) and per induction round")
    c.add_argument("--rerun", action="store_true", help="reclassify survivors that already have a class")
    c.add_argument("--witness", default="", metavar="FILTER",
                   help="first run the cocotb tests matching FILTER on src/ and on the mutant; "
                        "pass on src/ and fail on the mutant makes it a gap")
    c.set_defaults(fn=cmd_classify)
    sub.add_parser("report").set_defaults(fn=cmd_report)
    a = ap.parse_args()
    a.fn(a)


if __name__ == "__main__":
    main()
