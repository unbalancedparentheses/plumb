"""
Blind trial, HDMI CEC, checker side: cocotb test of the implementer's CEC initiator.

Loads `firmware/programs/blind_cec.pasm` (named by the implementer's INTERFACE.md; absent on the
checker's branch) into lane 2 at run time and plays the rest of the bus on `uio[0]` (wired-AND,
pull-up): an independent follower written from the CEC spec (`cec_model.CecChecker`) and, for
arbitration, a second initiator (`cec_model.CecInitiator`).

Every chip cycle is compared with the Lean golden model (`plumb-golden`). The comparison is
batched: the RTL runs ahead and a reader thread checks the golden outputs line by line, so
a divergence is still reported with its exact cycle. While no device changes its pull-down the
RTL is fast-forwarded with constant inputs, waking on any change of `uo_out`, `uio_out` or
`uio_oe`; the outputs of the skipped cycles are known (unchanged) and are still compared with
Lean cycle by cycle. See README.md for the run command and the expected run time.

Environment:
  CEC_PROGRAM=<path>   program to load (default firmware/programs/blind_cec.pasm)
  CEC_GOLDEN=0         run without the Lean lockstep (quick iteration only; not a pass)
"""

from __future__ import annotations

import os
import select
import subprocess
import sys
import time
from pathlib import Path
from typing import List, Optional, Sequence

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import First, RisingEdge, Timer
from cocotb.utils import get_sim_steps, get_sim_time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))


def _find_root() -> Path:
    for p in [Path.cwd(), *Path.cwd().parents, HERE, *HERE.parents]:
        if (p / "firmware" / "plumb_asm.py").exists():
            return p
    raise RuntimeError("cannot find the Plumb repository root (firmware/plumb_asm.py)")


ROOT = _find_root()
sys.path.insert(0, str(ROOT / "firmware"))

import plumb_asm  # noqa: E402
from rp2350_loader import (  # noqa: E402
    encode_spi_word_cycles, encode_stream_spi_word_cycles, make_host_rx_cmd, make_imem_cmd,
    make_lane_en_cmd, make_readback_lane_cmd, make_stream_en_cmd,
)

from cec_model import (  # noqa: E402
    BIT_PER_MAX, BIT_PER_NOM, BROADCAST, CecChecker, CecInitiator, FRAME_GAP, START_PER_MAX,
    STATUS_DONE, STATUS_EOM_LOST, STATUS_LOST, STATUS_NACK_LAST, STATUS_NACK_MID,
)

GOLDEN_BIN = ROOT / ".lake" / "build" / "bin" / "plumb-golden"
PROGRAM = Path(os.environ.get("CEC_PROGRAM", ROOT / "firmware" / "programs" / "blind_cec.pasm"))
LANE = 2
CLK_NS = 20                      # 50 MHz, as in INTERFACE.md (only cycles matter)
STATUS_NAMES = {0x00: "sending", STATUS_DONE: "done", STATUS_LOST: "lost/bus error",
                STATUS_NACK_MID: "NACK (not last)", STATUS_NACK_LAST: "NACK (last)",
                STATUS_EOM_LOST: "EOM read back 0"}


# ===================================================================== batched Lean lockstep
class Golden:
    """Lean lockstep through `lockstep_feeder.py` (its own process): records are run-length
    coalesced here, and the feeder compares every cycle with `plumb-golden`."""

    def __init__(self):
        self.proc = subprocess.Popen([sys.executable, "-I", str(HERE / "lockstep_feeder.py"), str(GOLDEN_BIN)],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.pend = None          # [first, count, key]
        self.fed = 0
        self.checked = 0
        self.error: Optional[str] = None

    def feed(self, first_cycle: int, count: int, rst: int, ui: int, uio: int, out) -> None:
        key = (rst, ui & 0xFF, uio & 0xFF) + tuple(out)
        p = self.pend
        if p is not None and p[2] == key and p[0] + p[1] == first_cycle:
            p[1] += count
        else:
            self._flush()
            self.pend = [first_cycle, count, key]
        self.fed += count

    def _flush(self) -> None:
        p = self.pend
        if p is None:
            return
        self.pend = None
        rst, ui, uio, uo, uo2, oe = p[2]
        try:
            self.proc.stdin.write(f"{p[0]} {p[1]} {rst} {ui:x} {uio:x} {uo:x} {uo2:x} {oe:x}\n")
        except OSError:
            self.poll(block=True)

    def poll(self, block: bool = False) -> None:
        if self.error is None and (block or select.select([self.proc.stdout], [], [], 0)[0]):
            line = self.proc.stdout.readline().strip()
            if line.startswith("ERR"):
                self.error = line[4:]
            elif line.startswith("OK"):
                self.checked = int(line.split()[1])
        if self.error:
            raise AssertionError(self.error)

    def close(self) -> None:
        self._flush()
        try:
            self.proc.stdin.close()
        except OSError:
            pass
        self.poll(block=True)
        self.proc.wait(timeout=60)


class Sim:
    """One chip cycle per `step`; `run_const` skips ahead while inputs are constant."""

    def __init__(self, dut, golden: bool):
        self.dut = dut
        self.cycle = 0
        self.out = (0, 0, 0)
        self.last_in = None
        self.P = get_sim_steps(CLK_NS, "ns")
        self.one_ns = get_sim_steps(1, "ns")
        self.golden = Golden() if golden else None
        self.skipped = 0

    def check_golden(self) -> None:
        if self.golden is not None:
            self.golden.poll()

    def _read(self):
        return (int(self.dut.uo_out.value), int(self.dut.uio_out.value), int(self.dut.uio_oe.value))

    async def step(self, rst: int, ui: int, uio: int):
        d = self.dut
        d.ena.value = 1
        d.rst_n.value = rst
        d.ui_in.value = ui & 0xFF
        d.uio_in.value = uio & 0xFF
        await RisingEdge(d.clk)
        await Timer(1, unit="ns")
        self.out = self._read()
        if self.golden is not None:
            self.golden.feed(self.cycle, 1, rst, ui, uio, self.out)
        self.last_in = (rst, ui & 0xFF, uio & 0xFF)
        self.cycle += 1
        return self.out

    async def run_const(self, n: int):
        """Advance up to `n` cycles with the inputs of the last step. Stops at the first cycle
        whose outputs differ from the previous cycle's. Returns that cycle's outputs."""
        d = self.dut
        k = self.cycle - 1                       # cycle whose outputs we hold
        t_k = get_sim_time("step")               # its sample point (edge + 1 ns)
        timer = Timer(n * self.P, unit="step")
        trig = await First(timer, d.uo_out.value_change, d.uio_out.value_change,
                           d.uio_oe.value_change)
        if trig is timer:
            j = k + n
        else:
            t = get_sim_time("step")
            j = k + (t - (t_k - self.one_ns) + self.P // 2) // self.P
            target = t_k + (j - k) * self.P
            if target > t:
                await Timer(target - t, unit="step")
        prev = self.out
        new = self._read()
        if trig is timer:
            assert new == prev, f"outputs changed at cycle {j} without a value-change event"
        if self.golden is not None:
            rst, ui, uio = self.last_in
            if j - k - 1 > 0:
                self.golden.feed(k + 1, j - k - 1, rst, ui, uio, prev)
            self.golden.feed(j, 1, rst, ui, uio, new)
        self.skipped += max(0, j - k - 1)
        self.out = new
        self.cycle = j + 1
        return new


# ===================================================================== bus and host
class CecBench:
    def __init__(self, dut, *, address: int = 0):
        golden = os.environ.get("CEC_GOLDEN", "1") != "0"
        if golden and not GOLDEN_BIN.exists():
            raise AssertionError(f"Lean golden model missing: {GOLDEN_BIN} (run `lake build plumb-golden`)"
                                 " or set CEC_GOLDEN=0 for a run without lockstep")
        self.dut = dut
        self.sim = Sim(dut, golden)
        self.chk = CecChecker(address=address)
        self.others: List[CecInitiator] = []
        self.line = 1
        self.changed = True
        self.ui_queue: List[int] = []
        self.electrical: List[str] = []
        self.t0 = time.time()
        self.n_v = 0

    # ---------------------------------------------------------------- one cycle
    def _observe(self, c: int, out) -> None:
        _, uio_out, uio_oe = out
        if uio_oe & 0xFE:
            self.electrical.append(f"cycle {c}: uio_oe = 0x{uio_oe:02x}: drives a pin other than uio[0]")
        if (uio_oe & 1) and (uio_out & 1):
            self.electrical.append(f"cycle {c}: uio[0] driven HIGH (open drain must only pull low)")
        dut_low = bool(uio_oe & 1)
        before = (self.chk.low, tuple(o.low for o in self.others))
        line = 0 if (dut_low or self.chk.low or any(o.low for o in self.others)) else 1
        for o in self.others:
            o.observe(c, line)
        self.chk.observe(c, dut_low, line)
        after = (self.chk.low, tuple(o.low for o in self.others))
        self.changed = line != self.line or before != after
        self.line = line

    async def tick(self, ui: int = 0x00, rst: int = 1) -> int:
        c = self.sim.cycle
        out = await self.sim.step(rst, ui, self.line)   # the chip senses last cycle's line
        self._observe(c, out)
        return out[0]

    async def send_cmd(self, word: int) -> int:
        uo = 0
        for ui in encode_spi_word_cycles(word):
            uo = await self.tick(ui)
        return uo

    async def reset(self) -> None:
        d = self.dut
        d.ena.value = 1
        d.rst_n.value = 0
        d.ui_in.value = 0
        d.uio_in.value = 0
        await RisingEdge(d.clk)
        for _ in range(3):
            await self.tick(0x00, rst=0)

    async def load(self, stream: bool) -> None:
        if not PROGRAM.exists():
            raise AssertionError(f"{PROGRAM} not found: copy the implementer's blind_cec.pasm there "
                                 "(or set CEC_PROGRAM); see docs/blind-trial/checkers/cec/README.md")
        words = plumb_asm.assemble(PROGRAM.read_text())
        assert len(words) <= 64, f"{len(words)} words do not fit one lane"
        await self.reset()
        for addr, w in enumerate(words):
            await self.send_cmd(make_imem_cmd(LANE, addr, w))
        if stream:
            await self.send_cmd(make_stream_en_cmd(True))
        self.started = False

    async def read_status(self) -> int:
        await self.send_cmd(make_readback_lane_cmd(LANE))
        uo = await self.tick(0x80)
        return uo

    def push_live(self, byte: int) -> None:
        assert not self.ui_queue
        self.ui_queue = list(encode_stream_spi_word_cycles(make_host_rx_cmd(LANE, byte), 0))

    # ---------------------------------------------------------------- run the bus
    async def advance(self, until: Optional[int] = None) -> None:
        """One step of the event loop: a single cycle, or a skip to the next event (or to cycle
        `until`)."""
        self.sim.check_golden()
        if self.ui_queue:
            await self.tick(self.ui_queue.pop(0))
            return
        c = self.sim.cycle - 1
        wake = min([self.chk.wake] + [o.wake for o in self.others] + ([until] if until else []))
        n = wake - c
        if self.changed or n <= 1 or self.sim.last_in != (1, 0, self.line):
            await self.tick(0x00)
            return
        n = min(n, 2_000_000)
        out = await self.sim.run_const(n)
        self._observe(self.sim.cycle - 1, out)

    async def run_until(self, pred, limit: int, what: str) -> None:
        end = self.sim.cycle + limit
        while not pred():
            if self.sim.cycle > end:
                raise AssertionError(f"timeout after {limit} cycles waiting for {what} (cycle {self.sim.cycle})")
            await self.advance()

    # ---------------------------------------------------------------- one message
    async def send(self, msg: Sequence[int], *, expect_status: int, expect_blocks: Optional[int] = None,
                   nack: Sequence[int] = (), reject: Sequence[int] = (),
                   competitor: Optional[CecInitiator] = None, expect_bus: Optional[Sequence[int]] = None,
                   label: str = "") -> None:
        msg = list(msg)
        nb = len(msg) if expect_blocks is None else expect_blocks
        chk = self.chk
        chk.nack_blocks, chk.reject_blocks = set(nack), set(reject)
        n_df, n_bf, n_v = len(chk.dut_frames), len(chk.frames), len(chk.violations)
        if competitor is not None:
            self.others = [competitor]
        t_begin = self.sim.cycle
        for b in msg[:4]:
            await self.send_cmd(make_host_rx_cmd(LANE, b))
        if not self.started:
            await self.send_cmd(make_lane_en_cmd(1 << LANE))
            self.started = True
        await self.tick(0x00)
        k = 4
        # Wait for the start bit, stream the rest, wait for the end of the frame.
        await self.run_until(lambda: len(chk.dut_frames) > n_df, 30 * BIT_PER_NOM, "the start bit")
        df = chk.dut_frames[n_df]
        limit = START_PER_MAX + len(msg) * 10 * BIT_PER_MAX + 2 * FRAME_GAP
        end = self.sim.cycle + limit
        # Done when the chip has had to stop and a whole bit period has passed with no new bit
        # (status is final ~2.4 ms after the last falling edge), the follower's frame is over and
        # the other initiator, if any, has finished. A bit sent later still counts: the checker
        # keeps watching through the next message and the end of the test.
        while True:
            until = None
            if df.end < 0 and df.stop_at >= 0:
                until = df.falls[-1] + BIT_PER_MAX + 1
            chip_done = df.end >= 0 or (until is not None and self.sim.cycle > until)
            line_done = chk._st == "idle" or chk._closed
            others_done = all(o.result is not None or o.start_cycle is None for o in self.others)
            if chip_done and line_done and others_done:
                break
            if self.sim.cycle > end:
                raise AssertionError(f"{label}: frame did not end within {limit} cycles")
            # Byte k is pushed once block k-3 has begun (bytes k-2, k-1 still queued, at most 3).
            if (k < len(msg) and not self.ui_queue and df.stop_at < 0
                    and len(df.falls) >= 10 * (k - 3) + 1):
                self.push_live(msg[k])
                k += 1
            await self.advance(until=until if until and until > self.sim.cycle else None)
        t_idle = self.sim.cycle + 5000
        while self.sim.cycle < t_idle or self.ui_queue:
            await self.advance(until=t_idle)
        status = await self.read_status()
        self.others = []
        # ------------------------------------------------ checks
        self.n_v = len(chk.violations)
        errs = [str(v) for v in chk.violations[n_v:]] + self.electrical
        self.electrical = []
        exp_bits: List[int] = []
        for i, b in enumerate(msg):
            exp_bits += [(b >> (7 - j)) & 1 for j in range(8)] + [1 if i == len(msg) - 1 else 0, 1]
        sent = df.bits
        if sent != exp_bits[:len(sent)]:
            errs.append(f"bits sent {sent} differ from the message's bits {exp_bits[:len(sent)]}")
        if expect_status != STATUS_LOST and len(sent) != 10 * nb:
            errs.append(f"DUT sent {len(sent)} bits, expected {nb} blocks ({10 * nb} bits)")
        if df.expected_status != expect_status:
            errs.append(f"wire-derived status 0x{(df.expected_status or 0):02x}, test expects 0x{expect_status:02x}")
        if status != expect_status:
            errs.append(f"program reports status 0x{status:02x} ({STATUS_NAMES.get(status, '?')}), "
                        f"expected 0x{expect_status:02x} ({STATUS_NAMES.get(expect_status)})")
        bf = chk.frames[n_bf:]
        want_bus = bytes(expect_bus if expect_bus is not None else msg[:nb])
        if len(bf) != 1 or bf[0].data != want_bus:
            errs.append(f"follower decoded {[f.data.hex() for f in bf]}, expected [{want_bus.hex()}]")
        if competitor is not None and competitor.result is None:
            errs.append("competitor never finished")
        dt = time.time() - self.t0
        info = (f"{label}: {bytes(msg).hex()} -> status 0x{status:02x}, line {bf[0].data.hex() if bf else '-'}, "
                f"SFT {df.sft / BIT_PER_NOM:.2f} periods, start low {df.start_low} period {df.start_period}, "
                f"cycles {t_begin}..{self.sim.cycle} ({self.sim.skipped} skipped), wall {dt:.0f} s")
        self.dut._log.info(info)
        for n in chk.notes:
            self.dut._log.info(f"  note: {n}")
        chk.notes.clear()
        assert not errs, info + "\n  " + "\n  ".join(errs)

    async def close(self, ok: bool) -> None:
        g = self.sim.golden
        if not ok:
            if g is not None:
                g.proc.kill()
            return
        # Let the last frame close (and catch any bit sent after the chip had to stop).
        chk = self.chk
        await self.run_until(lambda: chk._df is None and chk._st == "idle", 2 * FRAME_GAP, "the line to go idle")
        late = [str(v) for v in chk.violations[self.n_v:]] + self.electrical
        assert not late, "after the last message:\n  " + "\n  ".join(late)
        g = self.sim.golden
        if g is not None:
            t = time.time()
            self.dut._log.info(f"waiting for Lean to finish checking {g.fed} cycles")
            g.close()
            assert g.checked == g.fed == self.sim.cycle, (g.checked, g.fed, self.sim.cycle)
            self.dut._log.info(f"Lean lockstep: {g.checked} cycles bit-exact "
                               f"(waited {time.time() - t:.0f} s for the golden model)")
        else:
            self.dut._log.warning("CEC_GOLDEN=0: ran WITHOUT the Lean lockstep")


async def run(dut, stream: bool, body) -> None:
    cocotb.start_soon(Clock(dut.clk, CLK_NS, unit="ns").start())
    b = CecBench(dut, address=0)       # the follower is the TV, logical address 0
    ok = False
    try:
        await b.load(stream)
        await body(b)
        ok = True
    finally:
        await b.close(ok)


# ===================================================================== tests
@cocotb.test()
async def test_cec_a_directed_and_broadcast(dut):
    """Queued messages (<= 4 blocks), back to back: directed poll, directed 4 blocks, broadcast
    2 blocks, NACK on the last block, header NACK from an absent destination, broadcast poll
    rejected."""
    async def body(b):
        await b.send([0x40], expect_status=STATUS_DONE, label="directed poll 4->0")
        await b.send([0x40, 0x44, 0x41, 0x05], expect_status=STATUS_DONE, label="directed 4 blocks")
        await b.send([0x4F, 0x36], expect_status=STATUS_DONE, label="broadcast 2 blocks")
        await b.send([0x40, 0x8F], nack=[1], expect_status=STATUS_NACK_LAST, label="directed NACK on last block")
        await b.send([0x48, 0x46, 0x47], expect_status=STATUS_NACK_MID, expect_blocks=1,
                     label="absent destination 8: header NACK")
        await b.send([0x4F], reject=[0], expect_status=STATUS_NACK_LAST, label="broadcast poll rejected")
    await run(dut, False, body)


@cocotb.test()
async def test_cec_b_streamed_16_blocks(dut):
    """A 16-block directed message (the maximum), bytes 4..15 streamed live."""
    msg = [0x40, 0x47] + list(b"PLUMB CEC 16B") + [0x21]
    assert len(msg) == 16

    async def body(b):
        await b.send(msg, expect_status=STATUS_DONE, label="directed 16 blocks, streamed")
    await run(dut, True, body)


@cocotb.test()
async def test_cec_c_streamed_nack_and_reject(dut):
    """Streamed messages that fail part-way: directed 6 blocks NACKed on block 4 (the fifth),
    broadcast 5 blocks rejected on block 2; then a streamed broadcast of 5 blocks accepted."""
    async def body(b):
        await b.send([0x40, 0x64, 0x48, 0x45, 0x4C, 0x4F], nack=[4],
                     expect_status=STATUS_NACK_MID, expect_blocks=5, label="directed 6 blocks, NACK block 4")
        await b.send([0x4F, 0x84, 0x10, 0x00, 0x04], reject=[2],
                     expect_status=STATUS_NACK_MID, expect_blocks=3, label="broadcast 5 blocks, reject block 2")
        await b.send([0x4F, 0x87, 0x00, 0x0C, 0x03], expect_status=STATUS_DONE,
                     label="broadcast 5 blocks, accepted")
    await run(dut, True, body)


@cocotb.test()
async def test_cec_d_arbitration(dut):
    """A second initiator starts its start bit together with Plumb. Against STB1 (address 3)
    Plumb (address 4) loses on the second address bit and must stop; the retry after the
    other frame succeeds. Against address 5 Plumb wins and the other one backs off."""
    async def body(b):
        comp = CecInitiator([0x30], start_on_line_fall=True, name="STB1")
        await b.send([0x40, 0x04], competitor=comp, expect_status=STATUS_LOST, expect_bus=[0x30],
                     label="arbitration lost to 3->0")
        assert comp.result == STATUS_DONE, comp.result
        df = b.chk.dut_frames[-1]
        assert df.stop_at == 1 and df.stop_cause == "lost", (df.stop_at, df.stop_cause)
        await b.send([0x40, 0x04], expect_status=STATUS_DONE, label="retry after losing")
        comp = CecInitiator([0x50, 0x00], start_on_line_fall=True, name="Audio")
        await b.send([0x40, 0x9F], competitor=comp, expect_status=STATUS_DONE, label="arbitration won against 5->0")
        assert comp.result == STATUS_LOST and comp.lost_at == 3, (comp.result, comp.lost_at)
    await run(dut, False, body)
