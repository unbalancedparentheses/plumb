#!/usr/bin/env python3
"""Mutation testing for Plumb's RTL.

Plants one bug at a time in src/*.sv, runs the cocotb suite (Verilator, in
lockstep with the Lean golden model) and reports which bugs no test catches.

A mutant is
  killed    if any test fails or the simulation times out,
  survived  if all tests pass,
  invalid   if Verilator does not compile it.

Usage:
  scripts/mutants.py list                 # count candidate sites per operator
  scripts/mutants.py run [-n N] [-j J] [--seed S] [--ids 3,17]
  scripts/mutants.py report               # summarise build/mutants/results.json

Sites are enumerated deterministically, so a mutant id always names the same
bug for a given src/. The sample is drawn with --seed and stratified by file.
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
OUT = ROOT / "build" / "mutants"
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


def run_one(site: Site, timeout: int, keep: bool) -> dict:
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
    if not keep and status != "survived":
        shutil.rmtree(work, ignore_errors=True)
    else:
        shutil.rmtree(work / "build", ignore_errors=True)
    return {**asdict(site), "status": status, "reason": reason, "tests_ran": ran, "seconds": dt}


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
        futs = {ex.submit(run_one, s, a.timeout, a.keep): s for s in todo}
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
        lines += ["", "## Survivors", "", "| Id | Site | Change |", "|---|---|---|"]
        for r in surv:
            lines.append(f"| m{r['id']:05d} | `{r['file']}:{r['line']}` | `{r['old']}` → `{r['new']}` |")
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
    r.set_defaults(fn=cmd_run)
    sub.add_parser("report").set_defaults(fn=cmd_report)
    a = ap.parse_args()
    a.fn(a)


if __name__ == "__main__":
    main()
