"""Blind trial: LPC host (`blind_lpc.pasm` on lane 2, `blind_lpc_clk.pasm` on lane 3).

Every cycle runs in lockstep with the Lean golden model (LockstepHarness). The far end is a
behavioural LPC target written from the Intel LPC 1.1 specification: it samples LFRAME# and
LAD on LCLK rising edges, decodes START / CYCTYPE+DIR / ADDR / DATA / TAR, drives a
programmable SYNC sequence, read data and the closing TAR, and stops driving LAD when it sees
LFRAME# low. The wire model: LAD[3:0] have pull-ups, LFRAME# and LRESET# pull-ups, LCLK a
pull-down; a pad nobody drives takes its pull. Two drivers on LAD in the same cycle fail
the test. The interface is docs/blind-trial/lpc/INTERFACE.md.
"""

from __future__ import annotations

from typing import Dict, List, Optional

import cocotb
from cocotb.clock import Clock

from test_plumb import LockstepHarness
from rp2350_loader import make_host_rx_cmd, make_in_xbar_cmd, make_lane_en_cmd

LAD_LANE, CLK_LANE = 2, 3
IO_READ, IO_WRITE, MEM_READ, MEM_WRITE = 0x00, 0x20, 0x40, 0x60
ST_BUSY, ST_READY, ST_ERROR, ST_ABORT = 0x00, 0x08, 0x0A, 0x0C


class LpcTarget:
    """LPC target (I/O + memory) on the far end of the wire."""

    def __init__(self) -> None:
        self.io: Dict[int, int] = {}
        self.mem: Dict[int, int] = {}
        self.sync_plan: List[int] = [0x0]   # SYNC nibbles to drive (last one ends the wait)
        self.respond = True                 # False: no device decodes the address
        self.state = "idle"
        self.drive: Optional[int] = None    # nibble the target drives on LAD, None = released
        self.cycles: List[dict] = []        # decoded cycles
        self.errors: List[str] = []
        self.edges: List[tuple] = []        # (cycle, LFRAME#, LAD) at every LCLK rising edge
        self.lframe_low_run = 0
        self.aborts = 0

    def _schedule(self, cyc: dict) -> None:
        if not self.respond:
            self.plan: List[int] = []
            return
        plan = list(self.sync_plan)
        if cyc["dir"] == "r":
            space = self.io if cyc["space"] == "io" else self.mem
            v = space.get(cyc["addr"], 0xFF)
            cyc["data"] = v
            plan += [v & 0xF, v >> 4]
        plan += [0xF]                       # TAR clock 1: 1111, then release
        self.plan = plan

    def edge(self, cycle: int, lframe: int, lad: int) -> None:
        """LCLK rising edge. Returns nothing; updates self.drive for the next clock."""
        self.edges.append((cycle, lframe, lad))
        if lframe == 0:
            self.lframe_low_run += 1
            if self.lframe_low_run == 4 and lad == 0xF:
                self.aborts += 1
            self.drive = None               # stop driving on the next clock
            self.state = "start"
            self.start = lad
            return
        self.lframe_low_run = 0
        st = self.state
        if st == "start":
            if self.start != 0x0:
                self.state = "idle"
                return
            ct = lad
            if ct & 0xC == 0x0:
                space, n = "io", 4
            elif ct & 0xC == 0x4:
                space, n = "mem", 8
            else:
                self.errors.append(f"unsupported CYCTYPE {ct:04b}")
                self.state = "idle"
                return
            if ct & 1:
                self.errors.append(f"CYCTYPE bit 0 must be 0: {ct:04b}")
            self.cur = {"space": space, "dir": "w" if ct & 2 else "r", "addr": 0, "n": n,
                        "syncs": []}
            self.state = "addr"
        elif st == "addr":
            c = self.cur
            c["addr"] = (c["addr"] << 4) | lad
            c["n"] -= 1
            if c["n"] == 0:
                self.state = "wdata0" if c["dir"] == "w" else "tar0"
        elif st == "wdata0":
            self.cur["data"] = lad
            self.state = "wdata1"
        elif st == "wdata1":
            self.cur["data"] |= lad << 4
            self.state = "tar0"
        elif st == "tar0":
            if lad != 0xF:
                self.errors.append(f"host TAR clock 1 must be 1111, got {lad:04b}")
            self.state = "tar1"
        elif st == "tar1":
            if lad != 0xF:
                self.errors.append(f"host TAR clock 2 must float high, got {lad:04b}")
            self._schedule(self.cur)
            self.state = "target"
            self.drive = self.plan.pop(0) if self.plan else None
            return
        elif st == "target":
            # The nibble just clocked was ours (or nobody's).
            c = self.cur
            if len(c["syncs"]) < len(self.sync_plan) or not self.respond:
                c["syncs"].append(lad)
            if self.plan:
                self.drive = self.plan.pop(0)
            elif self.drive is not None:
                self.drive = None           # TAR clock 2: release
            else:
                if self.respond:
                    c2 = self.cur
                    if c2["dir"] == "w" and self.sync_plan[-1] in (0x0, 0xA):
                        space = self.io if c2["space"] == "io" else self.mem
                        space[c2["addr"]] = c2["data"]
                    self.cycles.append(c2)
                self.state = "idle"
        # idle: nothing


class LpcBus:
    def __init__(self, h: LockstepHarness, target: LpcTarget, lag: int = 0) -> None:
        self.h = h
        self.t = target
        self.lag = lag                      # extra cycles before the target's new LAD shows
        self.pending: List[tuple] = []
        self.uio_in = 0xFF & ~0x10          # LCLK pulled down, the rest pulled up
        self.prev_lclk = 0
        self.lclk_high = []                 # lengths of LCLK high pulses
        self._hi = 0
        self.last_rise = None
        self.last_fall = None
        self.periods: List[int] = []
        self.prev_host = None               # (LAD oe, LAD value, LFRAME#) last cycle
        self.host_change_after_fall: List[int] = []
        self.host_change_cycles: List[int] = []
        self.rises: List[int] = []

    async def step(self, ui: int = 0x00) -> None:
        uo, out, oe = await self.h.step(1, ui, self.uio_in)
        if not (ui & 0x80) and self.prev_lclk and not ((out >> 4) & 1 and oe & 0x10):
            self.last_fall = self.h.cycle
        if ui & 0x80:                       # cfg mode: pads float, nothing to time
            self.prev_host = None
        else:
            host = (oe & 0xF, out & 0xF if oe & 0xF else None, (out >> 5) & 1)
            if self.prev_host is not None and host != self.prev_host:
                assert not ((out >> 4) & 1), f"host output changed with LCLK high, cycle {self.h.cycle}"
                self.host_change_cycles.append(self.h.cycle)
                if self.last_fall is not None:
                    self.host_change_after_fall.append(self.h.cycle - self.last_fall)
            self.prev_host = host
        host_lad = oe & 0xF
        if host_lad and self.t.drive is not None:
            raise AssertionError(f"LAD contention at cycle {self.h.cycle}: host oe={host_lad:04b}")
        if host_lad not in (0x0, 0xF):
            raise AssertionError(f"LAD partly driven at cycle {self.h.cycle}: oe={host_lad:04b}")
        if host_lad:
            lad = out & 0xF
        elif self.t.drive is not None:
            lad = self.t.drive
        else:
            lad = 0xF
        lclk = (out >> 4) & 1 if oe & 0x10 else 0
        lframe = (out >> 5) & 1 if oe & 0x20 else 1
        lreset = (out >> 6) & 1 if oe & 0x40 else 1
        assert lreset == 1, "LRESET# must stay high"
        if lclk and not self.prev_lclk:
            if self.last_rise is not None:
                self.periods.append(self.h.cycle - self.last_rise)
            self.last_rise = self.h.cycle
            self.rises.append(self.h.cycle)
            before = self.t.drive
            self.t.edge(self.h.cycle, lframe, lad)
            # the target's new drive value reaches the wire `lag` cycles later
            self.pending.append((self.h.cycle + self.lag, self.t.drive))
            self.t.drive = before
            if host_lad and self.pending[-1][1] is not None:
                raise AssertionError(f"target drives while host drives, cycle {self.h.cycle}")
        while self.pending and self.pending[0][0] <= self.h.cycle:
            self.t.drive = self.pending.pop(0)[1]
        if lclk:
            self._hi += 1
        elif self._hi:
            self.lclk_high.append(self._hi)
            self._hi = 0
        self.prev_lclk = lclk
        tlad = self.t.drive if self.t.drive is not None else 0xF
        lad_level = lad if host_lad else tlad
        self.uio_in = (lad_level & 0xF) | (lclk << 4) | (lframe << 5) | (lreset << 6) | 0x80
        self.lclk = lclk

    async def run(self, n: int) -> None:
        for _ in range(n):
            await self.step()

    async def until_lclk_low(self) -> None:
        while getattr(self, "lclk", 0):
            await self.step()

    async def cfg(self, word: int) -> None:
        """One host SPI command in cfg mode. Only while LCLK is low (rule in INTERFACE.md)."""
        await self.until_lclk_low()
        for ui in __import__("rp2350_loader").encode_spi_word_cycles(word):
            await self.step(ui)

    async def read_rb(self, lane: int) -> int:
        await self.until_lclk_low()
        return await self._read(lane)

    async def _read(self, lane: int) -> int:
        from rp2350_loader import encode_spi_word_cycles, make_readback_lane_cmd
        for ui in encode_spi_word_cycles(make_readback_lane_cmd(lane)):
            await self.step(ui)
        uo, _, _ = await self.h.step(1, 0x80, self.uio_in)
        return uo

    async def transaction(self, c: int, addr: int, data: Optional[int] = None,
                          limit: int = 6000) -> tuple:
        nbytes = 4 if c & 0x40 else 2
        bs = [c] + [(addr >> (8 * i)) & 0xFF for i in reversed(range(nbytes))]
        if c & 0x20:
            bs.append(data)
        first, rest = bs[:4], bs[4:]
        for b in first:
            await self.cfg(make_host_rx_cmd(LAD_LANE, b))
        await self.run(200)                 # lane pops C and the first address byte
        for b in rest:
            await self.cfg(make_host_rx_cmd(LAD_LANE, b))
        spent = 0
        while True:
            await self.run(100)
            spent += 100
            st = await self.read_rb(LAD_LANE)
            if st != ST_BUSY:
                break
            assert spent < limit, "LPC cycle did not finish"
        await self.run(40)                  # lane 3 back to idle
        rb3 = await self.read_rb(CLK_LANE)
        return st, rb3


async def setup(dut, lag: int = 0) -> LpcBus:
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    await h.reset()
    await h.load_pasm(LAD_LANE, "blind_lpc.pasm")
    await h.load_pasm(CLK_LANE, "blind_lpc_clk.pasm")
    for k in range(4):                      # lane 3 inputs 0..3 <- uio_in[0..3] = LAD0..3
        await h.send_cmd(make_in_xbar_cmd(12 + k, 8 + k))
    t = LpcTarget()
    bus = LpcBus(h, t, lag)
    await bus.cfg(make_lane_en_cmd(0b1100))
    await bus.run(20)
    return bus


def timing_report(bus: LpcBus) -> dict:
    import bisect
    to_rise = []
    for c in bus.host_change_cycles:
        i = bisect.bisect_right(bus.rises, c)
        if i < len(bus.rises):
            to_rise.append(bus.rises[i] - c)
    return {"lclk_high": sorted(set(bus.lclk_high)), "min_period": min(bus.periods),
            "change_after_fall_min": min(bus.host_change_after_fall),
            "change_before_rise_min": min(to_rise)}


def lad_by_clock(t: LpcTarget, since: int) -> List[tuple]:
    return [(f, lad) for (c, f, lad) in t.edges if c >= since]


@cocotb.test()
async def test_blind_lpc_io_and_memory_cycles(dut):
    bus = await setup(dut)
    h, t = bus.h, bus.t
    try:
        _, out, oe = await h.step(1, 0, bus.uio_in)
        assert oe == 0x7F and out & 0x7F == 0x6F, f"idle: LAD=1111 driven, LCLK low, LFRAME# high ({out:02x}/{oe:02x})"

        # I/O write 0x5A to port 0x0080 (POST code), SYNC ready at once.
        t0 = h.cycle
        st, _ = await bus.transaction(IO_WRITE, 0x0080, 0x5A)
        assert st == ST_READY, f"status {st:#x}"
        assert t.io == {0x0080: 0x5A}, t.io
        nibs = lad_by_clock(t, t0)
        # START, CT, 4 addr, 2 data (LSN first), TAR 1111 x2, SYNC 0000, TAR 1111, float
        exp = [(0, 0x0), (1, 0x2), (1, 0x0), (1, 0x0), (1, 0x8), (1, 0x0), (1, 0xA), (1, 0x5),
               (1, 0xF), (1, 0xF), (1, 0x0), (1, 0xF), (1, 0xF)]
        assert nibs == exp, f"I/O write clocks: {nibs}"

        # I/O read of port 0x03F8 with two short waits.
        t.io[0x03F8] = 0xC3
        t.sync_plan = [0x5, 0x5, 0x0]
        t0 = h.cycle
        st, data = await bus.transaction(IO_READ, 0x03F8)
        assert (st, data) == (ST_READY, 0xC3), f"I/O read {st:#x} {data:#x}"
        nibs = lad_by_clock(t, t0)
        exp = [(0, 0x0), (1, 0x0), (1, 0x0), (1, 0x3), (1, 0xF), (1, 0x8), (1, 0xF), (1, 0xF),
               (1, 0x5), (1, 0x5), (1, 0x0), (1, 0x3), (1, 0xC), (1, 0xF), (1, 0xF)]
        assert nibs == exp, f"I/O read clocks: {nibs}"

        # Memory write and read back, 32-bit address, long wait on the read.
        t.sync_plan = [0x0]
        st, _ = await bus.transaction(MEM_WRITE, 0xFFFF_FFF0, 0xA5)
        assert st == ST_READY and t.mem == {0xFFFF_FFF0: 0xA5}, (st, t.mem)
        t.sync_plan = [0x6] * 12 + [0x0]
        t0 = h.cycle
        st, data = await bus.transaction(MEM_READ, 0xFFFF_FFF0)
        assert (st, data) == (ST_READY, 0xA5), f"memory read {st:#x} {data:#x}"
        nibs = lad_by_clock(t, t0)
        assert nibs[:10] == [(0, 0)] + [(1, n) for n in (0x4, 0xF, 0xF, 0xF, 0xF, 0xF, 0xF, 0xF, 0x0)]
        assert nibs[10:12] == [(1, 0xF), (1, 0xF)]
        assert nibs[12:25] == [(1, 0x6)] * 12 + [(1, 0x0)]
        assert nibs[25:] == [(1, 0x5), (1, 0xA), (1, 0xF), (1, 0xF)], nibs[25:]

        # Error SYNC on a read: data still transferred, status says error.
        t.mem[0x0000_1234] = 0x3C
        t.sync_plan = [0x5, 0xA]
        st, data = await bus.transaction(MEM_READ, 0x0000_1234)
        assert (st, data) == (ST_ERROR, 0x3C), f"error read {st:#x} {data:#x}"

        assert len(t.cycles) == 5 and not t.errors, (t.cycles, t.errors)
        rep = timing_report(bus)
        dut._log.info(f"timing {rep}, {h.cycle} cycles in lockstep with Lean")
        assert rep["lclk_high"] == [1], rep
        assert rep["change_after_fall_min"] >= 0 and rep["change_before_rise_min"] >= 2, rep
    finally:
        h.close()


@cocotb.test()
async def test_blind_lpc_no_response_abort(dut):
    bus = await setup(dut)
    h, t = bus.h, bus.t
    try:
        t.respond = False
        t0 = h.cycle
        st, nib = await bus.transaction(IO_READ, 0x0060)
        assert st == ST_ABORT and nib == 0x0F, f"abort status {st:#x} nibble {nib:#x}"
        nibs = lad_by_clock(t, t0)
        # START, CT, 4 addr, TAR x2, 3 clocks of 1111 (nobody), abort: LFRAME# low 4 clocks
        # with LAD 1111 on the 4th, then one clock with LFRAME# high.
        assert nibs[:8] == [(0, 0), (1, 0), (1, 0), (1, 0), (1, 6), (1, 0), (1, 0xF), (1, 0xF)], nibs
        assert nibs[8:11] == [(1, 0xF)] * 3, nibs
        assert [f for f, _ in nibs[11:15]] == [0, 0, 0, 0] and nibs[14][1] == 0xF, nibs
        assert nibs[15:] == [(1, 0xF)], nibs
        assert t.aborts == 1
        # The bus works again afterwards.
        t.respond = True
        t.sync_plan = [0x0]
        t.io[0x0061] = 0x42
        st, data = await bus.transaction(IO_READ, 0x0061)
        assert (st, data) == (ST_READY, 0x42), (st, data)
        assert not t.errors, t.errors
    finally:
        h.close()


@cocotb.test()
async def test_blind_lpc_slow_target(dut):
    """The target puts each nibble on LAD LAG cycles after the LCLK rising edge."""
    import os
    lag = int(os.environ.get("LPC_LAG", "3"))
    bus = await setup(dut, lag=lag)
    h, t = bus.h, bus.t
    try:
        t.io[0x002E] = 0x77
        t.sync_plan = [0x5, 0x0]
        st, data = await bus.transaction(IO_READ, 0x002E)
        assert (st, data) == (ST_READY, 0x77), (st, data)
        t.sync_plan = [0x6, 0x6, 0xA]
        st, _ = await bus.transaction(MEM_WRITE, 0x000F_0000, 0x99)
        assert st == ST_ERROR and t.mem == {0x000F_0000: 0x99}, (st, t.mem)
        assert not t.errors, t.errors
        dut._log.info(f"slow target lag={lag}: ok, timing {timing_report(bus)}")
    finally:
        h.close()
