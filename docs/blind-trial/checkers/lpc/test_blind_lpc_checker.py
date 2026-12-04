"""Blind trial, LPC: the checker's cocotb test.

Plumb runs the implementer's LPC host (lanes 2 and 3, `firmware/programs/blind_lpc.pasm` and
`blind_lpc_clk.pasm`, loaded at run time) against the checker's own LPC peripheral
(`lpc_peripheral.py`), in cycle-by-cycle lockstep with the Lean golden model when
`.lake/build/bin/plumb-golden` exists. Everything about how the host is driven comes from the
implementer's INTERFACE.md; nothing from the firmware.

Each cycle: the request's bytes are pushed into lane 2's host RX FIFO (4 in cfg mode, the
rest once the lane has stalled waiting for them), the bus runs until the peripheral has seen
the cycle end, then lane 2's status and lane 3's data are read back and compared with the
scoreboard. On every chip cycle the peripheral checks the wire (see CHECKER_NOTES.md); any
violation fails the test with its chip cycle and LPC clock number.

Environment: LPC_SEED (default 2026), LPC_RANDOM (number of random cycles, default 48).
"""
from __future__ import annotations

import os
import random
import sys
from pathlib import Path
from typing import List, Optional

import cocotb
from cocotb.clock import Clock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
for p in (HERE, ROOT / "test", ROOT / "firmware"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import plumb_asm  # noqa: E402
from rp2350_loader import (encode_spi_word_cycles, make_host_rx_cmd, make_imem_cmd,  # noqa: E402
                           make_in_xbar_cmd, make_lane_en_cmd, make_readback_lane_cmd)
from test_plumb import GOLDEN_BIN, LockstepHarness  # noqa: E402

from lpc_peripheral import (LCLK, LFRAME, LRESET, LpcPeripheral, Plan, Req, Scoreboard,  # noqa: E402
                            SYNC_ERROR, SYNC_LONG, SYNC_SHORT, random_plan, random_req)

PROG_DIR = ROOT / "firmware" / "programs"
PROGRAMS = {2: "blind_lpc.pasm", 3: "blind_lpc_clk.pasm"}
CFG = 0x80


class LpcBench:
    """Every chip step goes through `tick`, so the peripheral sees every cycle, cfg mode
    included (then all pads float to their pulls)."""

    def __init__(self, dut, h: LockstepHarness, model: LpcPeripheral):
        self.dut, self.h, self.m = dut, h, model
        self.cycle0 = h.cycle
        self.in_cfg = True
        self.lclk = 0
        self.last_rise = -10**9
        self.last_fall = -10**9
        self.uo = 0

    def chip_cycle(self, model_cycle: int) -> int:
        return model_cycle + self.cycle0

    async def tick(self, ui: int = 0) -> int:
        uin = self.m.uio_in()
        self.uo, out, oe = await self.h.step(1, ui, uin)
        self.m.observe(out, oe)
        lclk = (out >> 4) & 1 if (oe & LCLK) else 0
        if lclk and not self.lclk:
            self.last_rise = self.h.cycle
        if self.lclk and not lclk:
            self.last_fall = self.h.cycle
        self.lclk = lclk
        self.in_cfg = bool(ui & CFG)
        return self.uo

    async def run(self, n: int) -> None:
        for _ in range(n):
            await self.tick(0)

    async def enter_cfg(self) -> None:
        """INTERFACE.md: enter cfg mode only while LCLK is low. We go further and enter right
        after a falling edge (the next rise is then several lane cycles away) or when LCLK
        has been stopped for 40 cycles (the lane is waiting for bytes or idle)."""
        if self.in_cfg:
            return
        for _ in range(5000):
            if self.h.cycle == self.last_fall or self.h.cycle - self.last_rise > 40:
                return
            await self.tick(0)
        raise AssertionError(f"no safe point to enter cfg mode (cycle {self.h.cycle})")

    async def cmd(self, word: int) -> None:
        await self.enter_cfg()
        for ui in encode_spi_word_cycles(word):
            await self.tick(ui)

    async def leave_cfg(self) -> None:
        await self.tick(0)

    async def read_lane(self, lane: int) -> int:
        await self.cmd(make_readback_lane_cmd(lane))
        return await self.tick(CFG)

    async def push(self, data: List[int]) -> None:
        for b in data:
            await self.cmd(make_host_rx_cmd(2, b))

    async def wait_stall(self, limit: int = 3000) -> None:
        """Run until LCLK has not risen for 60 cycles (the lane waits for a byte)."""
        t0 = self.h.cycle  # judge fix: wait for this cycle's first LCLK rise, not the last cycle's
        for _ in range(limit):
            await self.tick(0)
            if self.last_rise >= t0 and self.h.cycle - self.last_rise >= 60:
                return

    def fail_on_violations(self) -> None:
        v = self.m.violations
        if v:
            lines = [f"chip cycle {self.chip_cycle(c)} (LPC clock {n}): {t}" for c, n, t in v[:12]]
            raise AssertionError(f"{len(v)} LPC protocol violation(s):\n  " + "\n  ".join(lines))


def load_programs():
    missing = [f for f in PROGRAMS.values() if not (PROG_DIR / f).exists()]
    assert not missing, (f"implementer firmware missing: {missing}; copy it into {PROG_DIR} "
                         "(see docs/blind-trial/checkers/lpc/CHECKER_NOTES.md)")
    return {lane: plumb_asm.assemble((PROG_DIR / name).read_text()) for lane, name in PROGRAMS.items()}


async def start_host(dut, h, programs):
    dut._log.info(f"Lean lockstep: {'ON' if h.enable_golden else 'OFF (no ' + str(GOLDEN_BIN) + ')'}")
    await h.reset()
    model = LpcPeripheral(seed=int(os.environ.get("LPC_SEED", "2026")))
    bench = LpcBench(dut, h, model)
    # INTERFACE.md "Loading and starting"
    for lane, words in programs.items():
        for addr, inst in enumerate(words):
            await bench.cmd(make_imem_cmd(lane, addr, inst))
    for k in range(4):
        await bench.cmd(make_in_xbar_cmd(12 + k, 8 + k))
    await bench.cmd(make_lane_en_cmd(0b1100))
    await bench.leave_cfg()
    await bench.run(50)
    # Idle bus (INTERFACE.md): LCLK low, LFRAME# high, LRESET# high, LAD driven 1111.
    out, oe = model._last_out, model._last_oe
    assert oe & 0x7F == 0x7F and out & 0x7F == (LFRAME | LRESET | 0xF), (
        f"idle bus after start: uio_out=0x{out:02x} uio_oe=0x{oe:02x}")
    bench.fail_on_violations()
    return h, model, bench


async def run_cycle(bench: LpcBench, sb: Scoreboard, req: Req, plan: Plan) -> List[str]:
    m = bench.m
    m.plans = [plan]
    nlog = len(m.log)
    data = req.host_bytes()
    await bench.push(data[:4])
    await bench.leave_cfg()
    if len(data) > 4:
        await bench.wait_stall()
        await bench.push(data[4:])
        await bench.leave_cfg()
    for _ in range(20000):
        await bench.tick(0)
        if len(m.log) > nlog and m.idle():
            break
    else:
        return [f"{req}: the cycle did not finish on the wire (peripheral state {m.state}, "
                f"{len(m.log) - nlog} cycles logged)"]
    await bench.run(30)
    status = await bench.read_lane(2)
    for _ in range(20):
        if status != 0x00:
            break
        await bench.leave_cfg()
        await bench.run(50)
        status = await bench.read_lane(2)
    rdata = await bench.read_lane(3)
    await bench.leave_cfg()
    logged = m.log[nlog] if len(m.log) > nlog else None
    if len(m.log) > nlog + 1:
        return [f"{req}: the peripheral saw {len(m.log) - nlog} cycles"]
    return sb.check(req, plan, status, None if (req.write and status != 0x0C) else rdata, logged)


async def run_list(dut, h, programs, cases) -> None:
    h, model, bench = await start_host(dut, h, programs)
    sb = Scoreboard(model)
    errs: List[str] = []
    try:
        for i, (req, plan) in enumerate(cases):
            e = await run_cycle(bench, sb, req, plan)
            dut._log.info(f"[{i}] {req} plan(waits={plan.waits} {'long' if plan.wait_code == SYNC_LONG else 'short'}, "
                          f"final={plan.final:04b}, respond={plan.respond}, reserved={plan.reserved}, "
                          f"delay={plan.delay}) -> {'ok' if not e else e}")
            errs += e
            bench.fail_on_violations()
            if len(errs) > 10 or any("did not finish" in x for x in e):
                break
        assert not errs, "result mismatches:\n  " + "\n  ".join(errs)
        bench.fail_on_violations()
        dut._log.info(f"PASS: {sb.checked} LPC cycles, {model.lclk_n} LPC clocks, {h.cycle} chip "
                      f"cycles, no protocol violation, Lean lockstep {'on' if h.enable_golden else 'off'}")
    finally:
        h.close()


def directed_cases():
    """Corner addresses and data, every SYNC outcome, the slowest and fastest target reaction."""
    return [
        (Req("io", True, 0x0080, 0xA5), Plan()),
        (Req("io", False, 0x0080), Plan()),                                   # reads the write back
        (Req("io", True, 0xFFFF, 0x00), Plan(delay=5)),
        (Req("io", False, 0xFFFF), Plan(delay=5)),
        (Req("io", False, 0x0000), Plan(waits=8, wait_code=SYNC_SHORT)),
        (Req("mem", True, 0xFFFFFFFF, 0xFF), Plan()),
        (Req("mem", False, 0xFFFFFFFF), Plan(waits=3)),
        (Req("mem", True, 0x00000000, 0x3C), Plan(waits=20, wait_code=SYNC_LONG, delay=3)),
        (Req("mem", False, 0x00000000), Plan(waits=25, wait_code=SYNC_LONG)),
        (Req("mem", False, 0x12345678), Plan(final=SYNC_ERROR)),             # data still returned
        (Req("io", True, 0x03F8, 0x81), Plan(final=SYNC_ERROR, waits=2)),
        (Req("io", False, 0x03F8), Plan()),                                   # not stored on error
        (Req("io", False, 0x0CF9), Plan(respond=False)),                      # no device: abort
        (Req("io", True, 0x0CF9, 0x06), Plan(respond=False, delay=5)),
        (Req("mem", False, 0xFED40000), Plan(respond=False)),
        (Req("mem", True, 0xFED40000, 0x77), Plan(respond=False)),
        (Req("io", False, 0x0060), Plan(reserved=0b0011)),                    # reserved SYNC
        (Req("mem", False, 0x000F0000), Plan(waits=2, reserved=0b1100)),
        (Req("io", False, 0x0064), Plan()),                                   # bus fine after aborts
        (Req("mem", True, 0x87654321, 0x5A), Plan(delay=2)),
        (Req("mem", False, 0x87654321), Plan(delay=4)),
    ]


def random_cases():
    rng = random.Random(int(os.environ.get("LPC_SEED", "2026")))
    used: list = []
    n = int(os.environ.get("LPC_RANDOM", "48"))
    return [(random_req(rng, used), random_plan(rng)) for _ in range(n)]


async def _cocotb_run(dut, cases) -> None:
    programs = load_programs()
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    await run_list(dut, LockstepHarness(dut), programs, cases)


@cocotb.test()
async def test_lpc_directed(dut):
    """Corner addresses and data, every SYNC outcome, the slowest and fastest target reaction."""
    await _cocotb_run(dut, directed_cases())


@cocotb.test()
async def test_lpc_random(dut):
    """Random I/O and memory reads and writes, random addresses and data, random target plans
    (waits, error SYNC, no response, reserved SYNC) and reaction delays 1-5 cycles."""
    await _cocotb_run(dut, random_cases())
