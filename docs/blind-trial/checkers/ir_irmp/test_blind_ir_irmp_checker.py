"""Blind trial, ir_irmp, checker side: Plumb as an IR remote transmitter, checked by an independent
receiver model (ir_model.py) on the demodulated pin uo_out[4] and the carrier pin uo_out[5].

Loads the implementer's programs at run time (named in the implementer's INTERFACE.md):
    lane 0: firmware/programs/blind_ir_irmp.pasm       (encoder, reads frames from lane 0's FIFO)
    lane 1: firmware/programs/blind_ir_irmp_mod.pasm   (timing and modulation, drives both pins)
They are not on the checker's branch; copy them in before running (see README.md).

Every cycle of every test is checked against the Lean model (`plumb-golden`), as the main suite
does, but in batches: the long idle stretches run in Verilator as single timer waits while a
background thread feeds the same stimulus to plumb-golden and run-length-compresses its output;
the two are compared cycle for cycle at the end of each test. IR_LOCKSTEP=0 turns this off.

Environment: IR_SEED (default 2026) chooses the random frames; IR_QUICK=1 sends one frame per
protocol (NEC: a frame and one repeat); IR_LOCKSTEP=0 skips the Lean comparison.
"""
from __future__ import annotations

import os
import queue
import random
import subprocess
import sys
import threading
from pathlib import Path
from typing import List, Optional, Tuple

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge, Timer
from cocotb.utils import get_sim_time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "firmware"))
sys.path.insert(0, str(ROOT / "test"))
sys.path.insert(0, str(HERE))

import plumb_asm  # noqa: E402
import ir_model as M  # noqa: E402
import selftest_ir_model  # noqa: E402
from rp2350_loader import (  # noqa: E402
    encode_spi_word_cycles,
    encode_stream_spi_word_cycles,
    make_host_rx_cmd,
    make_imem_cmd,
    make_lane_en_cmd,
    make_stream_en_cmd,
)

CLK_NS = 20                          # 50 MHz, the chip clock the IR timing is specified for
GOLDEN_BIN = ROOT / ".lake" / "build" / "bin" / "plumb-golden"
PROG_DIR = ROOT / "firmware" / "programs"
PROGRAMS = {0: "blind_ir_irmp.pasm", 1: "blind_ir_irmp_mod.pasm"}
CHUNK = 25_000                       # cycles per batch while waiting for an event (0.5 ms)
SEED = int(os.environ.get("IR_SEED", "2026"))
LOCKSTEP = os.environ.get("IR_LOCKSTEP", "1") != "0"
QUICK = os.environ.get("IR_QUICK", "0") != "0"      # one frame (+ one repeat for NEC) per protocol


# ---------------------------------------------------------------------------------------------
# Lean model in batches.
# ---------------------------------------------------------------------------------------------
class AsyncGolden:
    """plumb-golden fed from a writer thread; its output is run-length compressed by a reader
    thread, so it runs concurrently with Verilator."""

    def __init__(self) -> None:
        self.proc = subprocess.Popen([str(GOLDEN_BIN)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE)
        self.q: "queue.Queue" = queue.Queue()
        self.pending: Optional[List] = None
        self.runs: List[List] = []           # [[(uo, uio, oe), count], ...]
        self.error: Optional[str] = None
        self.tw = threading.Thread(target=self._write, daemon=True)
        self.tr = threading.Thread(target=self._read, daemon=True)
        self.tw.start()
        self.tr.start()

    def _write(self) -> None:
        try:
            while True:
                item = self.q.get()
                if item is None:
                    break
                line, n = item
                block = line * 8192
                while n >= 8192:
                    self.proc.stdin.write(block)
                    n -= 8192
                if n:
                    self.proc.stdin.write(line * n)
            self.proc.stdin.close()
        except Exception as e:  # pragma: no cover
            self.error = f"golden writer: {e}"

    def _read(self) -> None:
        runs = self.runs
        last, cnt = None, 0
        for raw in self.proc.stdout:
            if raw == last:
                cnt += 1
                continue
            if last is not None:
                runs.append([tuple(int(x, 16) for x in last.split()), cnt])
            last, cnt = raw, 1
        if last is not None:
            runs.append([tuple(int(x, 16) for x in last.split()), cnt])

    def feed(self, rst_n: int, ui: int, uio: int, n: int = 1) -> None:
        line = f"{rst_n} {ui & 0xFF:02x} {uio & 0xFF:02x}\n".encode()
        if self.pending and self.pending[0] == line:
            self.pending[1] += n
            return
        self.flush()
        self.pending = [line, n]

    def flush(self) -> None:
        if self.pending:
            self.q.put((self.pending[0], self.pending[1]))
            self.pending = None

    def finish(self) -> List[List]:
        self.flush()
        self.q.put(None)
        self.tw.join()
        self.tr.join()
        self.proc.wait(timeout=30)
        err = self.proc.stderr.read().decode()
        self.proc.stdout.close()
        self.proc.stderr.close()
        if self.proc.returncode:
            self.error = f"plumb-golden exited {self.proc.returncode}: {err[:500]}"
        return self.runs


# ---------------------------------------------------------------------------------------------
# Harness: per-cycle steps for configuration and pushes, single timer waits for idle stretches.
# ---------------------------------------------------------------------------------------------
class IrHarness:
    def __init__(self, dut) -> None:
        self.dut = dut
        self.cycle = 0
        self.last_edge = 0.0                 # ns of the rising edge of cycle self.cycle - 1
        self.last_in = (0, 0, 0)             # (rst_n, ui, uio) of the last cycle
        self.out = None                      # (uo, uio_out, uio_oe) of the last cycle
        self.rec: List[Tuple[int, int, int, int, int, int]] = []   # changes: cycle, ui, uio_in, uo, uio_out, oe
        self.ir: List[Tuple[int, int, int]] = []                   # changes of (uo[4], uo[5]) once recording
        self.ir_start: Optional[int] = None
        self.golden = AsyncGolden() if LOCKSTEP and GOLDEN_BIN.exists() else None

    # -- bookkeeping ---------------------------------------------------------------------------
    def _note(self, cycle: int, ui: int, uio: int, out: Tuple[int, int, int]) -> None:
        row = (cycle, ui, uio) + out
        if not self.rec or self.rec[-1][1:] != row[1:]:
            self.rec.append(row)
        self.out = out
        if self.ir_start is not None:
            lv = ((out[0] >> 4) & 1, (out[0] >> 5) & 1)
            if not self.ir or self.ir[-1][1:] != lv:
                self.ir.append((cycle,) + lv)

    def _read_out(self) -> Tuple[int, int, int]:
        d = self.dut
        return int(d.uo_out.value), int(d.uio_out.value), int(d.uio_oe.value)

    # -- per-cycle step ------------------------------------------------------------------------
    async def step(self, rst_n: int, ui: int, uio: int = 0) -> int:
        d = self.dut
        d.ena.value = 1
        d.rst_n.value = rst_n
        d.ui_in.value = ui & 0xFF
        d.uio_in.value = uio & 0xFF
        await RisingEdge(d.clk)
        await Timer(1, unit="ns")
        self.last_edge = get_sim_time(unit="ns") - 1
        out = self._read_out()
        self._note(self.cycle, ui, uio, out)
        if self.golden:
            self.golden.feed(rst_n, ui, uio)
        self.last_in = (rst_n, ui, uio)
        self.cycle += 1
        return out[0]

    async def reset(self) -> None:
        d = self.dut
        d.ena.value = 1
        d.rst_n.value = 0
        d.ui_in.value = 0
        d.uio_in.value = 0
        await RisingEdge(d.clk)
        for _ in range(3):
            await self.step(0, 0)

    async def send_cmd(self, word: int) -> None:
        for ui in encode_spi_word_cycles(word):
            await self.step(1, ui)

    async def push(self, byte: int) -> None:
        """Streaming-mode push into lane 0's FIFO (cfg_mode stays 0: the pins keep showing IR)."""
        for ui in encode_stream_spi_word_cycles(make_host_rx_cmd(0, byte), 0):
            await self.step(1, ui)
        await self.step(1, 0)

    # -- batched idle --------------------------------------------------------------------------
    async def idle(self, n: int) -> None:
        """n cycles with rst_n = 1, ui_in = uio_in = 0. Output changes are caught with value-change
        triggers and mapped to the cycle of the clock edge that caused them."""
        if n <= 0:
            return
        if self.last_in != (1, 0, 0):          # no input change inside the batch
            await self.step(1, 0)
            n -= 1
            if n == 0:
                return
        d = self.dut
        events: List[Tuple[float, int, int]] = []
        sigs = [d.uo_out, d.uio_out, d.uio_oe]

        async def watch(k: int) -> None:
            s = sigs[k]
            while True:
                await s.value_change
                events.append((get_sim_time(unit="ns"), k, int(s.value)))

        tasks = [cocotb.start_soon(watch(k)) for k in range(3)]
        await Timer(n * CLK_NS, unit="ns")
        for t in tasks:
            t.cancel()
        t0 = self.last_edge
        cur = list(self.out)
        base = self.cycle
        for t, k, v in events:
            j = int(round((t - t0) / CLK_NS))       # caused by the rising edge of cycle base + j - 1
            assert 1 <= j <= n, f"output change at {t} ns outside the batch ({t0} ns + {n} cycles)"
            cur[k] = v
            self._note(base + j - 1, 0, 0, tuple(cur))
        self.cycle += n
        self.last_edge = t0 + n * CLK_NS
        now = self._read_out()
        assert now == tuple(cur), f"batch reconstruction {cur} != sampled {now} at cycle {self.cycle - 1}"
        self.out = now
        if self.golden:
            self.golden.feed(1, 0, 0, n)
        self.last_in = (1, 0, 0)

    async def idle_until(self, cycle: int) -> None:
        await self.idle(cycle - self.cycle)

    async def wait_mark_after(self, c0: int, limit: int) -> int:
        """Run until the demodulated pin falls (a mark starts) at or after cycle c0."""
        while True:
            for c, d4, _ in reversed(self.ir):
                if c < c0:
                    break
                if d4 == 0:
                    first = [x for x in self.ir if x[0] >= c0 and x[1] == 0][0][0]
                    return first
            assert self.cycle - c0 < limit, f"no mark within {limit} cycles after cycle {c0}"
            await self.idle(CHUNK)

    async def wait_quiet(self, quiet_us: float, limit: int) -> int:
        """Run until the demodulated pin has been high (space) for quiet_us; returns the cycle at
        which that space began (the end of the last mark)."""
        c_start = self.cycle
        while True:
            last = self.ir[-1]
            if last[1] == 1 and M.us(self.cycle - last[0]) >= quiet_us:
                return last[0]
            assert self.cycle - c_start < limit, f"demodulated pin not quiet within {limit} cycles"
            await self.idle(CHUNK)

    # -- end of test ---------------------------------------------------------------------------
    def check_lockstep(self) -> str:
        if not self.golden:
            return "Lean lockstep OFF (IR_LOCKSTEP=0 or plumb-golden not built)"
        g = self.golden.finish()
        assert self.golden.error is None, self.golden.error
        # RTL output runs, from the change list
        r: List[List] = []
        for k, row in enumerate(self.rec):
            nxt = self.rec[k + 1][0] if k + 1 < len(self.rec) else self.cycle
            o = row[3:]
            if r and r[-1][0] == o:
                r[-1][1] += nxt - row[0]
            else:
                r.append([o, nxt - row[0]])
        gi = ri = 0
        cyc = 0
        gl = [list(x) for x in g]
        rl = [list(x) for x in r]
        while gi < len(gl) and ri < len(rl):
            go, gn = gl[gi]
            ro, rn = rl[ri]
            assert go == ro, (f"LOCKSTEP DIVERGENCE at cycle {cyc}: RTL uo/uio/oe = "
                              f"{' '.join(f'{x:02x}' for x in ro)}, Lean = {' '.join(f'{x:02x}' for x in go)}")
            m = min(gn, rn)
            cyc += m
            gl[gi][1] -= m
            rl[ri][1] -= m
            gi += gl[gi][1] == 0
            ri += rl[ri][1] == 0
        assert cyc == self.cycle, f"Lean model produced {cyc} cycles, RTL ran {self.cycle}"
        return f"{self.cycle} cycles bit-exact against the Lean model (batched lockstep)"

    def write_vcd(self, name: str) -> None:
        d = os.environ.get("PLUMB_CAPTURE_DIR")
        if not d:
            return
        groups = ["ui", "uo", "uio", "uioout", "uiooe", "uioin"]
        names = [f"{g}{k}" for g in groups for k in range(8)]
        ids = [chr(33 + i) for i in range(len(names))]
        bits = lambda v: [(v >> k) & 1 for k in range(8)]  # noqa: E731
        p = Path(d) / f"{name}.vcd"
        p.parent.mkdir(parents=True, exist_ok=True)
        with p.open("w") as f:
            f.write("$timescale 1 ns $end\n$scope module plumb $end\n")
            for n, i in zip(names, ids):
                f.write(f"$var wire 1 {i} {n} $end\n")
            f.write("$upscope $end\n$enddefinitions $end\n")
            prev = None
            for c, ui, uio_in, uo, uio_out, oe in self.rec:
                bus = [(o if e else i) for o, e, i in zip(bits(uio_out), bits(oe), bits(uio_in))]
                row = bits(ui) + bits(uo) + bus + bits(uio_out) + bits(oe) + bits(uio_in)
                ch = [f"{b}{i}" for b, i, q in zip(row, ids, prev or [None] * len(row)) if b != q]
                if ch:
                    f.write(f"#{c * CLK_NS}\n" + "\n".join(ch) + "\n")
                prev = row
            f.write(f"#{self.cycle * CLK_NS}\n")

    def close(self) -> None:
        if self.golden and self.golden.proc.poll() is None:
            self.golden.proc.kill()


# ---------------------------------------------------------------------------------------------
# Host side, from INTERFACE.md: header proto << 6 | nbits, payload in wire order, LSB first.
# ---------------------------------------------------------------------------------------------
def host_bytes(f: M.Frame) -> List[int]:
    proto = {"NEC": 0, "NEC_REPEAT": 0, "SAMSUNG32": 1, "SIRC12": 2, "SIRC15": 2, "SIRC20": 2, "RC5": 3}[f.proto]
    bits = M.frame_bits(f)                  # my own wire order, from the specs
    t = sum(b << i for i, b in enumerate(bits))
    return [proto << 6 | len(bits)] + [(t >> (8 * k)) & 0xFF for k in range((len(bits) + 7) // 8)]


def check_host_bytes_against_interface_examples() -> None:
    """The two worked examples in INTERFACE.md, encoded independently by frame_bits()."""
    assert host_bytes(M.nec(0x00, 0xFF, 0x16, 0xE9)) == [0x20, 0x00, 0xFF, 0x16, 0xE9]
    assert host_bytes(M.rc5(0, 5, 0x35)) == [0xCE, 0xA3, 0x2B]
    assert host_bytes(M.nec_repeat()) == [0x00]


async def bring_up(dut) -> IrHarness:
    missing = [p for p in PROGRAMS.values() if not (PROG_DIR / p).exists()]
    assert not missing, (f"implementer firmware not found: {missing} in {PROG_DIR}; copy it in "
                         f"(see docs/blind-trial/checkers/ir_irmp/README.md)")
    cocotb.start_soon(Clock(dut.clk, CLK_NS, unit="ns", impl="gpi").start())
    h = IrHarness(dut)
    await h.reset()
    for lane, name in PROGRAMS.items():
        words = plumb_asm.assemble((PROG_DIR / name).read_text())
        for addr, w in enumerate(words):
            await h.send_cmd(make_imem_cmd(lane, addr, w))
    await h.send_cmd(make_stream_en_cmd(True))
    await h.send_cmd(make_lane_en_cmd(0b0011))
    # From here cfg_mode = 0: the pins are the IR signal. uo_out[4] is 0 until lane 1 runs.
    h.ir_start = h.cycle
    for _ in range(16):
        uo = await h.step(1, 0)
        if (uo >> 4) & 1:
            break
    assert (h.out[0] >> 4) & 1, "uo_out[4] (demodulated IR) not idle high within 16 cycles of enabling the lanes"
    # Drop the cycles before lane 1 drove the pin high.
    first_hi = next(c for c, d4, _ in h.ir if d4 == 1)
    h.ir = [x for x in h.ir if x[0] >= first_hi]
    h.ir_start = first_hi
    await h.idle(M.cyc(5_000))              # 5 ms idle: no carrier, no mark
    return h


async def send_plan(h: IrHarness, plan: List[Tuple[M.Frame, bool]]) -> List[M.Frame]:
    """plan: (frame, is_repeat). A repeat is pushed so that it starts one nominal repeat period
    after the previous frame (2 units early: INTERFACE.md says a frame starts 1-2 units after the
    header is read); a new key press is pushed 10 ms after the previous frame ends."""
    prev_start = None
    for f, rpt in plan:
        unit = M.cyc(M.unit_us(f.proto))
        if rpt and prev_start is not None:
            target = prev_start + M.cyc(M.period_us(f.proto)) - 2 * unit
        else:
            target = h.cycle
        await h.idle_until(target)
        push_at = h.cycle
        bs = host_bytes(f)
        for b in bs[:4]:
            await h.push(b)
        limit = M.cyc(200_000)
        if len(bs) > 4:                       # FIFO holds 4: the rest after the frame has started
            await h.wait_mark_after(push_at, limit)
            await h.idle(16)
            for b in bs[4:]:
                await h.push(b)
        mark = await h.wait_mark_after(push_at, limit)
        prev_start = mark - (M.cyc(M.RC5_HALF) if f.proto == "RC5" else 0)
        await h.wait_quiet(M.TAIL_GAP_US, limit)
    await h.idle(M.cyc(5_000))                # 5 ms more (15 ms of quiet in all): nothing else may appear
    return [f for f, _ in plan]


def measure(rep: M.Report, ir) -> str:
    """A short log of what was measured: distinct mark and space lengths, carrier frequency."""
    marks = M.runs(ir, ir[-1][0] + 1, 1, 0)
    pulses = M.runs(ir, ir[-1][0] + 1, 2, 1)
    ml = sorted({round(M.us(b - a), 1) for a, b in marks})
    rises = [a for a, _ in pulses]
    pers = sorted({b - a for a, b in zip(rises, rises[1:]) if b - a < 2000})
    his = sorted({b - a for a, b in pulses})
    return (f"mark lengths (us) {ml[:12]}; carrier periods (cycles) {pers}; carrier high (cycles) {his[:6]}")


async def run_protocol(dut, label: str, plan: List[Tuple[M.Frame, bool]]) -> None:
    check_host_bytes_against_interface_examples()
    if QUICK:
        plan = plan[:2] if label == "nec" else plan[:1]
    h = await bring_up(dut)
    try:
        sent = await send_plan(h, plan)
        rep = M.Receiver().decode(h.ir, h.cycle)
        got = rep.decoded()
        for d in rep.frames:
            dut._log.info(f"  decoded at cycle {d.start}: {d.frame}")
        for n in rep.notes:
            dut._log.info(f"  note: {n}")
        dut._log.info("  " + measure(rep, h.ir))
        h.write_vcd(f"test_blind_ir_irmp_{label}")
        problems = []
        if got != sent:
            problems.append(f"decoded {[str(x) for x in got]}\n  sent    {[str(x) for x in sent]}")
        if rep.violations:
            problems.append(f"{len(rep.violations)} receiver violations:\n{rep.summary()}")
        ls = h.check_lockstep()
        assert not problems, f"{label}: " + "\n".join(problems)
        dut._log.info(f"PASS {label}: {len(sent)} frames decoded with no violation; {ls}")
    finally:
        h.close()


# ---------------------------------------------------------------------------------------------
# Tests.
# ---------------------------------------------------------------------------------------------
@cocotb.test()
async def test_ir_00_receiver_model_selftest(dut):
    """The receiver model against the pure-Python reference transmitter (no chip involved)."""
    p = selftest_ir_model.test_positive()
    n = selftest_ir_model.test_negative()
    check_host_bytes_against_interface_examples()
    dut._log.info(f"PASS receiver self-test: {p} clean sequences, {n} faults detected")


@cocotb.test()
async def test_ir_00b_batched_harness_selfcheck(dut):
    """The batched harness itself, on a public program (uart_tx.pasm, 8 cycles per bit): bytes pushed
    in streaming mode, idle in odd-sized batches, every cycle compared with the Lean model, and the
    UART frames recovered from the reconstructed pin record."""
    cocotb.start_soon(Clock(dut.clk, CLK_NS, unit="ns", impl="gpi").start())
    h = IrHarness(dut)
    try:
        await h.reset()
        for addr, w in enumerate(plumb_asm.assemble((PROG_DIR / "uart_tx.pasm").read_text())):
            await h.send_cmd(make_imem_cmd(0, addr, w))
        await h.send_cmd(make_stream_en_cmd(True))
        await h.send_cmd(make_lane_en_cmd(0b0001))
        c0 = h.cycle
        for b in (0xA5, 0x3C):
            await h.push(b)
            for n in (1, 2, 37, 5, 113, 3):
                await h.idle(n)
        await h.idle(500)
        wave = []
        for k, row in enumerate(h.rec):
            nxt = h.rec[k + 1][0] if k + 1 < len(h.rec) else h.cycle
            for c in range(max(row[0], c0), nxt):
                wave.append(row[3] & 1)
        got, i = [], 0
        while i < len(wave) - 80:              # 8N1, 8 cycles per bit, sampled mid-bit
            if wave[i] == 1 and wave[i + 1] == 0:
                s = i + 1
                got.append(sum(wave[s + 8 * (k + 1) + 4] << k for k in range(8)))
                assert wave[s + 8 * 9 + 4] == 1, "stop bit"
                i = s + 8 * 10 - 2
            i += 1
        assert got == [0xA5, 0x3C], f"UART decoded {[hex(x) for x in got]}"
        ls = h.check_lockstep()
        dut._log.info(f"PASS batched harness self-check: UART {[hex(x) for x in got]}; {ls}")
    finally:
        h.close()


@cocotb.test()
async def test_ir_01_nec(dut):
    """NEC: a standard frame (address, ~address, command, ~command), two repeat codes at the
    108 ms period, then an extended-address frame (16-bit address)."""
    rng = random.Random(SEED * 10 + 1)
    a, c = rng.randrange(256), rng.randrange(256)
    a16, c2 = rng.randrange(1 << 16), rng.randrange(256)
    if (a16 & 0xFF) ^ (a16 >> 8) == 0xFF:
        a16 ^= 0x0100
    plan = [(M.nec(a, a ^ 0xFF, c, c ^ 0xFF), False), (M.nec_repeat(), True), (M.nec_repeat(), True),
            (M.nec(a16 & 0xFF, a16 >> 8, c2, c2 ^ 0xFF), False)]
    await run_protocol(dut, "nec", plan)


@cocotb.test()
async def test_ir_02_samsung32(dut):
    """Samsung32: custom, custom, data, ~data; the frame repeated at 108 ms, then a new one."""
    rng = random.Random(SEED * 10 + 2)
    c1, d1, c2, d2 = (rng.randrange(256) for _ in range(4))
    f1 = M.samsung32(c1, c1, d1, d1 ^ 0xFF)
    plan = [(f1, False), (f1, True), (M.samsung32(c2, c2, d2, d2 ^ 0xFF), False)]
    await run_protocol(dut, "samsung32", plan)


@cocotb.test()
async def test_ir_03_sirc(dut):
    """Sony SIRC: a 12-bit frame sent twice (45 ms period), a 15-bit and a 20-bit frame."""
    rng = random.Random(SEED * 10 + 3)
    f12 = M.sirc(12, rng.randrange(128), rng.randrange(32))
    f15 = M.sirc(15, rng.randrange(128), rng.randrange(256))
    f20 = M.sirc(20, rng.randrange(128), rng.randrange(32), rng.randrange(256))
    plan = [(f12, False), (f12, True), (f15, False), (f20, False)]
    await run_protocol(dut, "sirc", plan)


@cocotb.test()
async def test_ir_04_rc5(dut):
    """Philips RC-5: a frame repeated at 113.8 ms (same toggle), then an RC-5X frame (command >= 64,
    S2 = 0) with the toggle bit flipped."""
    rng = random.Random(SEED * 10 + 4)
    t = rng.randrange(2)
    f1 = M.rc5(t, rng.randrange(32), rng.randrange(64))
    f2 = M.rc5(1 - t, rng.randrange(32), 64 + rng.randrange(64))
    plan = [(f1, False), (f1, True), (f2, False)]
    await run_protocol(dut, "rc5", plan)
