"""Self-test of the LPC peripheral model against the reference host (`lpc_ref_host.py`).

1. Clean traffic: random I/O and memory reads and writes, random addresses and data, random
   target plans (0-8 short waits, 1-20 long waits, error SYNC, no response, reserved SYNC,
   reaction delay 1-5 cycles), random LCLK periods: no violation, every result as expected.
2. One fault at a time in the host: the check it targets must fire.

Run: python3 selftest_lpc_model.py   (exit status 0 when every case passes)
"""
from __future__ import annotations

import random
import sys
from pathlib import Path
from typing import List, Optional

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lpc_peripheral import (LpcPeripheral, Plan, Req, Scoreboard, SYNC_ERROR, SYNC_LONG,
                            random_plan, random_req)
from lpc_ref_host import FAULTS, RefHost


def run(pairs, fault: Optional[str] = None, seed: int = 0, strict: bool = True):
    m = LpcPeripheral(seed=seed, strict_interface=strict)
    host = RefHost(seed=seed, fault=fault)
    sb = Scoreboard(m)
    errs: List[str] = []
    for req, plan in pairs:
        m.plans = [plan]
        host.queue.append(req)
        nlog, nres = len(m.log), len(host.results)
        for _ in range(20000):
            out, oe = host.step(m.uio_in())
            m.observe(out, oe)
            if len(host.results) > nres and m.idle():
                break
        else:
            errs.append(f"{req}: host did not finish")
            break
        for _ in range(20):                      # a few idle cycles
            m.observe(*host.step(m.uio_in()))
        status, data = host.results[-1]
        logged = m.log[nlog] if len(m.log) > nlog else None
        errs += sb.check(req, plan, status, data, logged)
    return m, errs


def clean(n: int, seed: int, strict: bool = True):
    rng = random.Random(seed)
    used: list = []
    pairs = [(random_req(rng, used), random_plan(rng)) for _ in range(n)]
    m, errs = run(pairs, seed=seed, strict=strict)
    kinds = {}
    for req, plan in pairs:
        k = ("abort" if (not plan.respond or plan.reserved is not None)
             else "error" if plan.final == SYNC_ERROR else "ready")
        kinds[k] = kinds.get(k, 0) + 1
    return m, errs, kinds


# fault -> (request, plan, text that must appear in a violation or a scoreboard error)
CASES = {
    "cyctype_bit0": (Req("io", False, 0x2E), Plan(), "bit 0 must be driven 0"),
    "cyctype_dma": (Req("io", True, 0x2E, 0x11), Plan(), "DMA CYCTYPE"),
    "start_reserved": (Req("io", False, 0x2E), Plan(), "reserved START"),
    "addr_lsn_first": (Req("mem", False, 0x12345678), Plan(), "address nibble order"),
    "wdata_msn_first": (Req("io", True, 0x80, 0x5A), Plan(), "data nibble order"),
    "rdata_msn_first": (Req("io", False, 0x81), Plan(), "host data"),
    "tar1_not_ones": (Req("io", False, 0x60), Plan(), "host TAR clock 1 must be 1111"),
    "tar2_driven": (Req("io", False, 0x60), Plan(), "must tri-state LAD on TAR clock 2"),
    "host_drives_in_sync": (Req("io", False, 0x60), Plan(waits=2), "LAD contention"),
    "frame_mid": (Req("mem", True, 0xFFFF0000, 3), Plan(), "LFRAME# low for 1 clocks"),
    "short_abort": (Req("io", False, 0x3F8), Plan(respond=False), "LFRAME# low for 2 clocks"),
    "abort_no_stop": (Req("io", False, 0x3F8), Plan(respond=False), "did not drive LAD=1111"),
    "abort_then_start": (Req("io", False, 0x3F8), Plan(respond=False), "abort must end"),
    "early_abort": (Req("io", False, 0x3F8), Plan(respond=False), "abort after 1 undefined"),
    "abort_on_wait": (Req("io", False, 0x3F8), Plan(waits=6, wait_code=SYNC_LONG), "abort after 0 undefined"),
    "no_abort": (Req("io", False, 0x3F8), Plan(respond=False), "and no abort"),
    "setup0": (Req("io", True, 0x1234, 9), Plan(), "setup < 1"),
    "clk_high2": (Req("io", False, 0x70), Plan(), "LCLK high for more than 1"),
    "lreset": (Req("io", False, 0x70), Plan(), "LRESET# asserted"),
    "start_two_clocks": (Req("io", False, 0x70), Plan(), "LFRAME# low 2 clocks at START"),
}


def main() -> int:
    fails = 0
    for seed in (1, 2, 3):
        m, errs, kinds = clean(300, seed)
        ok = not m.violations and not errs
        fails += not ok
        print(f"clean seed {seed}: 300 cycles {kinds}, {m.lclk_n} LPC clocks, {m.cycle + 1} chip "
              f"cycles, {len(m.violations)} violations, {len(errs)} result errors -> "
              f"{'PASS' if ok else 'FAIL'}")
        for v in m.violations[:5]:
            print("   ", v)
        for e in errs[:5]:
            print("   ", e)
    m, errs, _ = clean(100, 9, strict=False)
    ok = not m.violations and not errs
    fails += not ok
    print(f"clean, spec-only checks: {'PASS' if ok else 'FAIL'}")

    assert set(CASES) == set(FAULTS)
    for fault, (req, plan, text) in CASES.items():
        m, errs = run([(req, plan)], fault=fault, seed=5)
        msgs = [f"cycle {c} LCLK#{n}: {t}" for c, n, t in m.violations] + errs
        hit = [x for x in msgs if text in x]
        ok = bool(hit)
        fails += not ok
        print(f"fault {fault:20s} {'PASS' if ok else 'FAIL'}: {hit[0] if hit else msgs}")
    # The extended START (LFRAME# low 2 clocks, 4.2.1.12) is legal: spec-only checks stay quiet.
    m, errs = run([(Req("io", False, 0x70), Plan())], fault="start_two_clocks", seed=5, strict=False)
    ok = not m.violations and not errs
    fails += not ok
    print(f"extended START accepted by the spec-only checks: {'PASS' if ok else 'FAIL'} {m.violations} {errs}")
    print("SELFTEST", "PASS" if fails == 0 else f"FAIL ({fails})")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
