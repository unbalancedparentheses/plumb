"""Blind trial, DALI, checker side: Plumb as a single-master DALI control device against an
independent control-gear model (`dali_gear.py`), in cycle lockstep with the Lean model.

The program is the one INTERFACE.md names, `firmware/programs/blind_dali.pasm`, assembled at
run time (set DALI_PASM to use another file). It runs on lane 2; the DALI bus is the
open-drain pad uio[0]. Every cycle the gear model sees the chip's drive and answers on the
same wired-AND line; the bus level goes back to the chip on uio_in[0].

Per transaction (INTERFACE.md, "Host protocol"): push C, then the C frame bytes, to lane 2;
leave configuration mode for the documented maximum transaction time; read the status; push
one fetch byte; read the data byte. The test checks

  * the forward frame the gear decoded equals the bytes pushed, and every forward-frame rule
    of IEC 62386-101 (bit timing, Manchester, start bit, size, stop condition, settling);
  * the status and data byte: 0x0A and the byte for a valid answer, 0x09 and 0x00 for no
    answer, 0x0E for a corrupted answer;
  * no pin rule is broken (uio[0] open drain only, uio[3:1] never driven);
  * RTL and Lean model agree on every output on every cycle (batched comparison).

Environment:
  DALI_N       random transactions in test_dali_random (default 12)
  DALI_SEED    random seed (default 2026)
  DALI_KINDS   comma-separated answer kinds to use (default: all; see EXPECTED_STATUS)
  DALI_PASM    program path (default firmware/programs/blind_dali.pasm)
  DALI_GOLDEN  0 disables the Lean lockstep (default 1)
  DALI_BATCH   max cycles per lockstep batch (default 50000, capped by the pipe size)
  PLUMB_CAPTURE_DIR  write <dir>/<test>.vcd (same signals as test/pin_capture.py)
"""
from __future__ import annotations

import os
import random
import subprocess
import sys
import time
from pathlib import Path
from typing import List, Optional, Tuple

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, First, RisingEdge, Timer, ValueChange
from cocotb.utils import get_sim_time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "firmware"))

import plumb_asm  # noqa: E402
from rp2350_loader import (  # noqa: E402
    encode_spi_word_cycles, make_host_rx_cmd, make_imem_cmd, make_lane_en_cmd,
    make_readback_lane_cmd,
)
from dali_gear import (  # noqa: E402
    AnswerPlan, DaliGear, GEAR_CMDS, SPECIAL_CMDS, SETTLE_FB_MIN_US, SETTLE_FB_MAX_US,
    SEND_TWICE_MAX_US,
)

LANE = 2
CLK_HZ = 50e6
GOLDEN_BIN = ROOT / ".lake" / "build" / "bin" / "plumb-golden"
PASM = Path(os.environ.get("DALI_PASM", ROOT / "firmware" / "programs" / "blind_dali.pasm"))

ST_NOANSWER, ST_ANSWER, ST_INVALID = 0x09, 0x0A, 0x0E
EXPECTED_STATUS = {"none": ST_NOANSWER, "valid": ST_ANSWER, "corrupt_spec": ST_INVALID,
                   "corrupt_short": ST_INVALID, "corrupt_long": ST_INVALID,
                   "corrupt_timing": ST_INVALID}
CORRUPT_KINDS = ["corrupt_spec", "corrupt_short", "corrupt_long", "corrupt_timing"]

BIT_CYCLES = 41_666


def budget_cycles(c: int) -> int:
    """INTERFACE.md: a transaction is over at most 34 ms + (8C + 1) bit times after the lane
    reads C. Rounded up to 10,000 cycles."""
    n = int(34e-3 * CLK_HZ) + (8 * c + 1) * BIT_CYCLES
    return -(-n // 10_000) * 10_000


class Chip:
    """tt_um_plumb + gear model on the DALI bus + batched Lean lockstep + optional VCD."""

    def __init__(self, dut, gear: DaliGear):
        self.dut = dut
        self.gear = gear
        self.cycle = 0
        self.chip_low = False
        self.ui = None
        self.uio = None
        self.rst = None
        self.batch = int(os.environ.get("DALI_BATCH", "50000"))
        self.proc = None
        if os.environ.get("DALI_GOLDEN", "1") != "0":
            assert GOLDEN_BIN.exists(), f"{GOLDEN_BIN} missing: run `lake build plumb-golden`"
            self.proc = subprocess.Popen([str(GOLDEN_BIN)], stdin=subprocess.PIPE,
                                         stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                         text=True, bufsize=1 << 16)
        if self.proc is not None:
            pipe = 1 << 16
            try:                                # bigger pipes: bigger batches (Linux only)
                import fcntl
                for fd in (self.proc.stdin.fileno(), self.proc.stdout.fileno()):
                    fcntl.fcntl(fd, 1031, 1 << 20)          # F_SETPIPE_SZ
                pipe = min(fcntl.fcntl(fd, 1032) for fd in (self.proc.stdin.fileno(),
                                                             self.proc.stdout.fileno()))
            except Exception:
                pass
            # two batches of 9-byte output lines must fit in the pipe, or Lean blocks while
            # the test blocks writing the next batch
            self.batch = min(self.batch, pipe // 20)
        self.inflight: List[list] = []
        self.g_n = 0
        self.g_in: List[str] = []
        self.g_out: List[Tuple[int, int, int, int]] = []    # (cycle, uo, uio_out, uio_oe)
        self.golden_cycles = 0
        cap = os.environ.get("PLUMB_CAPTURE_DIR")
        self.cap_dir = Path(cap) if cap else None
        self.cap: List[Tuple[int, int, int, int, int, int]] = []
        self.cap_last = None
        self.pin_errors = 0
        self.last_out = (0, 0, 0)
        self.chunking = os.environ.get("DALI_CHUNK", "1") != "0"
        self.stepped = 0                 # cycles stepped one by one (the rest in chunks)

    # ------------------------------------------------------------------ lockstep
    def _golden_add(self, c: int, n: int, rst_n: int, ui: int, uio_in: int,
                    out: Tuple[int, int, int]) -> None:
        """Queue n cycles (from cycle c) of identical inputs and expected identical outputs.
        Split so that no batch exceeds self.batch cycles (the pipes must hold two batches)."""
        line = f"{rst_n} {ui:02x} {uio_in:02x}\n"
        exp = "%02x %02x %02x\n" % out
        while n > 0:
            m = min(n, self.batch - self.g_n)
            self.g_in.append(line * m)
            self.g_out.append((c, m, exp))
            self.g_n += m
            c += m
            n -= m
            if self.g_n >= self.batch:
                self._golden_sync()

    def _golden_sync(self, final: bool = False) -> None:
        """Send the pending batch to the Lean model and compare the batch before it (one batch
        in flight, so Lean runs while the simulator does). final: compare everything.
        plumb-golden prints one fixed-width line `uo uio_out uio_oe` per cycle, so a run of
        identical outputs is compared as one string; a mismatch is located to its cycle."""
        if self.proc is None:
            return
        if self.g_in:
            self.proc.stdin.write("".join(self.g_in))
            self.proc.stdin.flush()
            self.inflight.append(self.g_out)
            self.g_in, self.g_out, self.g_n = [], [], 0
        while len(self.inflight) > (0 if final else 1):
            for c0, n, exp in self.inflight.pop(0):
                got = self.proc.stdout.read(9 * n)
                if got == exp * n:
                    self.golden_cycles += n
                    continue
                if len(got) < 9 * n:
                    raise RuntimeError(f"plumb-golden stopped near cycle {c0}: {self.proc.stderr.read()}")
                for i in range(n):
                    g = got[9 * i:9 * i + 9]
                    if g != exp:
                        raise AssertionError(
                            f"LOCKSTEP DIVERGENCE at cycle {c0 + i}: RTL (uo uio_out uio_oe) = "
                            f"{exp.strip()}, Lean = {g.strip()}")

    def close(self) -> None:
        try:
            self._golden_sync(final=True)
        finally:
            if self.proc is not None:
                self.proc.stdin.close()
                self.proc.wait(timeout=10)
                self.proc.stdout.close()
                self.proc.stderr.close()
                self.proc = None
            if self.cap_dir is not None and self.cap:
                self._write_vcd()

    # ------------------------------------------------------------------ one cycle
    async def step(self, ui: int, rst_n: int = 1) -> int:
        dut = self.dut
        c = self.cycle
        gear_low = self.gear.tick(c, self.chip_low)
        uio_in = 0 if (self.chip_low or gear_low) else 1
        if rst_n != self.rst:
            dut.rst_n.value = rst_n
            self.rst = rst_n
        if ui != self.ui:
            dut.ui_in.value = ui
            self.ui = ui
        if uio_in != self.uio:
            dut.uio_in.value = uio_in
            self.uio = uio_in
        await RisingEdge(dut.clk)
        await Timer(1, unit="ns")
        self.stepped += 1
        return self._outputs(c, rst_n, ui, uio_in)

    def _outputs(self, c: int, rst_n: int, ui: int, uio_in: int) -> int:
        """Read the outputs after the edge that ends cycle c; lockstep, pin checks, capture."""
        dut = self.dut
        uo = int(dut.uo_out.value)
        uio_out = int(dut.uio_out.value)
        oe = int(dut.uio_oe.value)
        self.last_out = (uo, uio_out, oe)
        if self.proc is not None:
            self._golden_add(c, 1, rst_n, ui, uio_in, self.last_out)
        if oe & 0x0E or (oe & 1 and uio_out & 1):
            self.pin_errors += 1
            if self.pin_errors <= 20:
                self.gear._violate(c, "pins", f"uio_oe=0x{oe:02x} uio_out=0x{uio_out:02x}: only "
                                   "uio[0] may be driven, and only low (open drain)")
        self.chip_low = bool(oe & 1) and not (uio_out & 1)
        if self.cap_dir is not None:
            s = (ui, uio_in, uo, uio_out, oe)
            if s != self.cap_last:
                self.cap.append((c,) + s)
                self.cap_last = s
        self.cycle = c + 1
        return uo

    async def run(self, n: int, ui: int = 0x00) -> None:
        """Run n cycles with ui_in constant. Stretches where no input can change (no gear event
        due, same inputs as the last cycle) are run as one ClockCycles wait raced against any
        output change; every cycle is still sent to the Lean model and compared, so a wrong
        cycle count here shows up as a lockstep divergence."""
        end = self.cycle + n
        g = self.gear
        while self.cycle < end:
            nxt = min(end, g.next_change, g.close_at if g.close_at is not None else end)
            k = nxt - self.cycle
            if not self.chunking or k < 32 or ui != self.ui or self.rst != 1:
                await self.step(ui)
            else:
                await self._chunk(ui, k)

    async def _chunk(self, ui: int, k: int) -> None:
        dut = self.dut
        c = self.cycle
        gear_low = self.gear.tick(c, self.chip_low)
        uio_in = 0 if (self.chip_low or gear_low) else 1
        if uio_in != self.uio:                # an input changes: step this cycle normally
            self.cycle = c                    # (tick at c is idempotent: no edge, no event)
            await self.step(ui)
            return
        old = self.last_out
        t0 = get_sim_time(unit="ns")          # 1 ns after the edge that ended cycle c - 1
        await First(ClockCycles(dut.clk, k), ValueChange(dut.uo_out), ValueChange(dut.uio_out),
                    ValueChange(dut.uio_oe))
        tf = get_sim_time(unit="ns")
        j = int(round((tf - (t0 - 1)) / 20.0))   # the edge (1..k) where it fired
        assert 1 <= j <= k, (t0, tf, j, k)
        if tf != t0 - 1 + 20 * j:
            raise AssertionError(f"output change off the clock edge at {tf} ns (cycle {c})")
        await Timer(1, unit="ns")
        if self.proc is not None and j > 1:   # cycles c .. c+j-2: outputs unchanged
            self._golden_add(c, j - 1, 1, ui, uio_in, old)
        self._outputs(c + j - 1, 1, ui, uio_in)
        self.cycle = c + j

    async def reset(self) -> None:
        self.dut.ena.value = 1
        for _ in range(3):
            await self.step(0x00, rst_n=0)

    async def send_cmd(self, word: int) -> int:
        uo = 0
        for ui in encode_spi_word_cycles(word):
            uo = await self.step(ui)
        return uo

    async def read_host_tx(self, lane: int) -> int:
        await self.send_cmd(make_readback_lane_cmd(lane))
        return await self.step(0x80)

    async def load_pasm(self, lane: int, path: Path) -> List[int]:
        words = plumb_asm.assemble(path.read_text())
        assert len(words) <= 64, f"{path.name}: {len(words)} words (64 max)"
        for addr, inst in enumerate(words):
            await self.send_cmd(make_imem_cmd(lane, addr, inst))
        return words

    def _write_vcd(self) -> None:
        name = os.environ.get("DALI_VCD_NAME", "test_blind_dali_checker")
        path = self.cap_dir / f"{name}.vcd"
        path.parent.mkdir(parents=True, exist_ok=True)
        groups = ["ui", "uo", "uio", "uioout", "uiooe", "uioin"]
        names = [f"{g}{k}" for g in groups for k in range(8)]
        ids = [chr(33 + i) for i in range(len(names))]
        bits = lambda v: [(v >> k) & 1 for k in range(8)]
        prev = None
        with path.open("w") as f:
            f.write("$timescale 1 ns $end\n$scope module plumb $end\n")
            for n, i in zip(names, ids):
                f.write(f"$var wire 1 {i} {n} $end\n")
            f.write("$upscope $end\n$enddefinitions $end\n")
            for c, ui, uio_in, uo, uio_out, oe in self.cap:
                bus = [(o if e else i) for o, e, i in zip(bits(uio_out), bits(oe), bits(uio_in))]
                row = bits(ui) + bits(uo) + bus + bits(uio_out) + bits(oe) + bits(uio_in)
                ch = [f"{b}{i}" for b, i, p in zip(row, ids, prev or [None] * len(row)) if b != p]
                if ch:
                    f.write(f"#{c * 20}\n" + "\n".join(ch) + "\n")
                prev = row
            f.write(f"#{self.cycle * 20}\n")


# ---------------------------------------------------------------------- transactions
async def setup(dut, name: str) -> Tuple[Chip, DaliGear]:
    if not PASM.exists():
        raise AssertionError(
            f"{PASM} not found. The implementer's program is not on the checker branch; copy "
            "blind_dali.pasm into firmware/programs/ (or set DALI_PASM) and run again.")
    os.environ["DALI_VCD_NAME"] = name
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())
    gear = DaliGear(clk_hz=CLK_HZ, log=dut._log)
    chip = Chip(dut, gear)
    await chip.reset()
    words = await chip.load_pasm(LANE, PASM)
    dut._log.info(f"loaded {PASM.name}: {len(words)} words on lane {LANE}")
    await chip.send_cmd(make_lane_en_cmd(1 << LANE))
    await chip.run(200)
    return chip, gear


async def transaction(chip: Chip, frame: bytes, push: Optional[List[int]] = None):
    """One host transaction; returns (status, data, cycle the lane was released to run)."""
    push = push if push is not None else [len(frame)] + list(frame)
    for b in push:
        await chip.send_cmd(make_host_rx_cmd(LANE, b))
    t_run = chip.cycle
    await chip.run(budget_cycles(push[0]))
    status = await chip.read_host_tx(LANE)
    await chip.send_cmd(make_host_rx_cmd(LANE, 0x00))      # fetch byte
    await chip.run(16)
    data = await chip.read_host_tx(LANE)
    await chip.run(64)
    return status, data, t_run


def random_frame(rng: random.Random, c: int) -> bytes:
    if c == 2:
        r = rng.random()
        if r < 0.4:          # a real gear command to a random address form
            addr = rng.choice([0xFF, 0xFD, (rng.randrange(64) << 1) | 1,
                               0x80 | (rng.randrange(16) << 1) | 1])
            return bytes([addr, rng.choice(sorted(GEAR_CMDS))])
        if r < 0.55:         # a special command
            return bytes([rng.choice(sorted(SPECIAL_CMDS)), rng.randrange(256)])
        return bytes(rng.randrange(256) for _ in range(2))
    return bytes(rng.randrange(256) for _ in range(3))


def edge_grid_report(gear: DaliGear, f) -> str:
    return (f"half bits {min(f.halves_us):.2f}..{max(f.halves_us):.2f} us"
            if f.halves_us else "no edges")


def check_transaction(dut, gear: DaliGear, n_frames_before: int, frame: bytes, plan: AnswerPlan,
                      status: int, data: int, t_run: int, failures: List[str], tag: str) -> None:
    new = gear.frames[n_frames_before:]
    if len(new) != 1:
        failures.append(f"{tag}: gear saw {len(new)} forward frames (expected 1)")
        return
    f = new[0]
    if not f.valid or f.data != frame:
        failures.append(f"{tag}: gear decoded {f.data.hex() or '(invalid)'} (pushed {frame.hex()}); "
                        + "; ".join(map(str, f.violations)))
    exp = EXPECTED_STATUS[plan.kind]
    if status != exp:
        failures.append(f"{tag}: status 0x{status:02x}, expected 0x{exp:02x} ({plan.kind})")
    if plan.kind == "valid" and data != plan.data:
        failures.append(f"{tag}: data 0x{data:02x}, expected 0x{plan.data:02x}")
    if plan.kind == "none" and data != 0x00:
        failures.append(f"{tag}: data 0x{data:02x} after no answer, expected 0x00")
    dut._log.info(
        f"{tag}: FF {frame.hex()} [{f.decoded.get('address', '')} {f.decoded.get('name', f.decoded.get('kind', ''))}] "
        f"start {f.start} (+{f.start - t_run} after run), {edge_grid_report(gear, f)}; "
        f"answer {plan.kind} 0x{plan.data:02x} settle {plan.settle_us:.0f} us x{plan.scale:.3f}"
        + (f" BF {f.bf_start}..{f.bf_end}" if f.bf_start is not None else "")
        + f" -> status 0x{status:02x} data 0x{data:02x}")


def finish(dut, chip: Chip, gear: DaliGear, failures: List[str], t0: float,
           expected=()) -> None:
    chip.close()
    gear.finish(chip.cycle)
    errs = [v for v in gear.errors() if not any(v is e for e in expected)]
    for v in expected:
        dut._log.info(f"expected violation: {v}")
    warns = [v for v in gear.violations if v.severity != "error"]
    for v in warns:
        dut._log.warning(str(v))
    wall = time.time() - t0
    dut._log.info(f"{chip.cycle} cycles ({chip.cycle / CLK_HZ * 1e3:.1f} ms of bus time, "
                  f"{chip.stepped} stepped singly), "
                  f"{chip.golden_cycles} checked against Lean, {len(errs)} errors, "
                  f"{len(warns)} warnings, {wall:.0f} s wall")
    msgs = failures + [str(v) for v in errs]
    assert not msgs, f"{len(msgs)} failures:\n" + "\n".join(msgs[:60])


# ---------------------------------------------------------------------- tests
@cocotb.test()
async def test_dali_random(dut):
    """Random 16/24-bit forward frames; answer, no answer, corrupt answer; gear timing +-10 %."""
    t0 = time.time()
    seed = int(os.environ.get("DALI_SEED", "2026"))
    n = int(os.environ.get("DALI_N", "12"))
    rng = random.Random(seed)
    chip, gear = await setup(dut, "test_dali_random")
    failures: List[str] = []
    # The first transactions cover every answer kind and the corners of the timing windows;
    # the rest are random.
    corners = [("valid", SETTLE_FB_MIN_US, 0.9), ("valid", SETTLE_FB_MAX_US, 1.1),
               ("none", 8000.0, 1.0), ("corrupt_spec", SETTLE_FB_MIN_US, 1.0),
               ("valid", SETTLE_FB_MAX_US, 0.9), ("valid", SETTLE_FB_MIN_US, 1.1),
               ("corrupt_short", 8000.0, 1.1), ("corrupt_long", 8000.0, 0.9),
               ("corrupt_timing", 8000.0, 1.0)]
    kinds = os.environ.get("DALI_KINDS", "").split(",") if os.environ.get("DALI_KINDS") else \
        list(EXPECTED_STATUS)
    corners = [k for k in corners if k[0] in kinds]
    weights = {"valid": 5, "none": 2}
    try:
        for i in range(n):
            if i < len(corners):
                kind, settle, scale = corners[i]
            else:
                kind = rng.choices(kinds, [weights.get(k, 1) for k in kinds])[0]
                settle = rng.uniform(SETTLE_FB_MIN_US, SETTLE_FB_MAX_US)
                scale = rng.uniform(0.9, 1.1)
            c = 2 if (i % 3 != 2) else 3
            frame = random_frame(rng, c)
            plan = AnswerPlan(kind=kind, data=rng.randrange(256), settle_us=settle, scale=scale,
                              jitter=0.0 if scale in (0.9, 1.1) else 0.01,
                              seed=rng.randrange(1 << 30))
            gear.queue(plan)
            before = len(gear.frames)
            status, data, t_run = await transaction(chip, frame)
            check_transaction(dut, gear, before, frame, plan, status, data, t_run, failures,
                              f"T{i:02d}")
    finally:
        finish(dut, chip, gear, failures, t0)


@cocotb.test()
async def test_dali_send_twice(dut):
    """A send-twice configuration command: both forward frames within 100 ms, no answers."""
    t0 = time.time()
    chip, gear = await setup(dut, "test_dali_send_twice")
    failures: List[str] = []
    try:
        frame = bytes([0xFF, 0x20])        # broadcast RESET, a send-twice command
        for k in range(2):
            plan = AnswerPlan("none")
            gear.queue(plan)
            before = len(gear.frames)
            status, data, t_run = await transaction(chip, frame)
            check_transaction(dut, gear, before, frame, plan, status, data, t_run, failures, f"twice{k}")
        if len(gear.frames) >= 2:
            a, b = gear.frames[-2], gear.frames[-1]
            gap = gear.to_us(b.start - a.end)
            dut._log.info(f"send twice: second frame starts {gap:.0f} us after the first ends")
            if gap > SEND_TWICE_MAX_US:
                failures.append(f"send-twice gap {gap:.0f} us > {SEND_TWICE_MAX_US:.0f} us "
                                f"(cycle {b.start})")
    finally:
        finish(dut, chip, gear, failures, t0)


@cocotb.test()
async def test_dali_missing_byte_aborts(dut):
    """C = 2 with only one byte pushed: status 0x01 (one byte not sent), bus released, and the
    next transaction works."""
    t0 = time.time()
    chip, gear = await setup(dut, "test_dali_missing_byte_aborts")
    failures: List[str] = []
    expected = []
    try:
        gear.queue(AnswerPlan("none"))
        status, data, t_run = await transaction(chip, b"", push=[2, 0xFF])
        dut._log.info(f"aborted frame: status 0x{status:02x}")
        if status != 0x01:
            failures.append(f"status 0x{status:02x}, expected 0x01 (one byte not sent)")
        if chip.chip_low:
            failures.append(f"bus still pulled low at cycle {chip.cycle}")
        if len(gear.frames) != 1:
            failures.append(f"gear saw {len(gear.frames)} frames on the bus, expected 1 truncated")
        else:
            f = gear.frames[0]
            dut._log.info(f"truncated frame as the gear saw it: valid={f.valid} bits={f.bits} "
                          f"halves={['%.0f' % h for h in f.halves_us]}")
            if f.valid:
                failures.append(f"truncated frame decoded as a valid frame {f.data.hex()}")
            # a truncated frame breaks the forward-frame rules: that is the point of this test
            expected = list(f.violations)
        plan = AnswerPlan("valid", 0x5A, 7000.0, 1.0)
        gear.queue(plan)
        before = len(gear.frames)
        frame = bytes([0xFF, 0x91])
        status, data, t_run = await transaction(chip, frame)
        check_transaction(dut, gear, before, frame, plan, status, data, t_run, failures, "after")
    finally:
        finish(dut, chip, gear, failures, t0, expected)
