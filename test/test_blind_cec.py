"""
Blind protocol trial: HDMI CEC initiator (`firmware/programs/blind_cec.pasm`), lane 2, open
drain on `uio[0]`. See docs/blind-trial/cec/INTERFACE.md.

Run: make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_cec

Every cycle is checked against the Lean golden model (`plumb-golden`), as in test_plumb.py. CEC
frames are long (one bit is 120,000 cycles), so the golden model's answers are read back in
batches: its inputs are sent every cycle, and the RTL outputs of each cycle are compared with its
answer for that cycle at most `BATCH` cycles later. The far end of the wire (followers, a
competing initiator) is modelled from the CEC specification (HDMI 1.4b Supplement 1), with
its timing windows, not from the program.
"""

from __future__ import annotations

import collections
import subprocess
from typing import List, Optional

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge, Timer

from test_plumb import LockstepHarness
from rp2350_loader import (
    encode_stream_spi_word_cycles,
    make_host_rx_cmd,
    make_lane_en_cmd,
    make_stream_en_cmd,
)

MS = 50_000  # cycles per millisecond at 50 MHz
BATCH = 1024


class BatchedLockstepHarness(LockstepHarness):
    """LockstepHarness with the golden model's replies checked in batches (same per-cycle check)."""

    def __init__(self, dut):
        super().__init__(dut)
        self.pending = collections.deque()

    def _drain(self) -> None:
        while self.pending:
            cyc, rst_n, ui, uio, got = self.pending.popleft()
            line = self.proc.stdout.readline().strip()
            if not line:
                raise RuntimeError(f"plumb-golden exited at cycle {cyc}: {self.proc.stderr.read()}")
            gold = tuple(int(x, 16) for x in line.split())
            assert got == gold, (
                f"LOCKSTEP DIVERGENCE at cycle {cyc} (rst_n={rst_n}, ui_in=0x{ui:02x}, uio_in=0x{uio:02x}): "
                f"RTL {tuple(hex(v) for v in got)} vs Lean {tuple(hex(v) for v in gold)}"
            )

    async def step(self, rst_n: int, ui_in: int, uio_in: int):
        self.dut.ena.value = 1
        self.dut.rst_n.value = rst_n
        self.dut.ui_in.value = ui_in & 0xFF
        self.dut.uio_in.value = uio_in & 0xFF
        await RisingEdge(self.dut.clk)
        await Timer(1, unit="ns")
        got = (int(self.dut.uo_out.value), int(self.dut.uio_out.value), int(self.dut.uio_oe.value))
        if self.proc is not None:
            self.proc.stdin.write(f"{rst_n} {ui_in:02x} {uio_in:02x}\n")
            self.pending.append((self.cycle, rst_n, ui_in & 0xFF, uio_in & 0xFF, got))
            if len(self.pending) >= BATCH:
                self.proc.stdin.flush()
                self._drain()
        if self.capture is not None:
            self.capture.append((ui_in & 0xFF, uio_in & 0xFF, *got))
        self.cycle += 1
        return got

    def close(self) -> None:
        if self.proc is not None:
            self.proc.stdin.flush()
            self._drain()
        super().close()

    async def read_host_tx(self, lane: int) -> int:
        if self.proc is not None:
            self.proc.stdin.flush()
            self._drain()
        return await super().read_host_tx(lane)


# --- CEC far end, from the specification -------------------------------------------------------

START_LOW = (3.5 * MS, 3.9 * MS)
START_PERIOD = (4.3 * MS, 4.7 * MS)
ONE_LOW = (0.4 * MS, 0.8 * MS)
ZERO_LOW = (1.3 * MS, 1.7 * MS)
BIT_PERIOD = (2.05 * MS, 2.75 * MS)
SAMPLE = int(1.05 * MS)  # follower's nominal sample point
ACK_LOW = int(1.5 * MS)  # follower holds an ACK (logical 0) this long


def within(v, rng) -> bool:
    return rng[0] <= v <= rng[1]


class CecFollower:
    """A CEC device at logical address `addr` watching the line. It finds start bits by their
    low time, samples each bit at 1.05 ms after its falling edge, groups bits into blocks (8 data
    bits MSB first, EOM, ACK) and, on the ACK bit of each block, pulls the line low for 1.5 ms if
    the frame is addressed to it (and `online`), or if it is a broadcast and `reject_broadcast`.
    It records every frame with the timing of each bit."""

    def __init__(self, addr: int, online: bool = True, reject_broadcast: bool = False):
        self.addr, self.online, self.reject = addr, online, reject_broadcast
        self.t = 0
        self.prev = 1
        self.fall: Optional[int] = None
        self.drive_until = -1
        self.cur: Optional[dict] = None
        self.frames: List[dict] = []
        self.last_rise = 0
        self.rises: List[int] = []

    def pulls_low(self) -> bool:
        return self.t < self.drive_until

    def _finish(self, complete: bool) -> None:
        c = self.cur
        n = len(c["bits"]) // 10
        c["blocks"] = [sum(b << (7 - i) for i, b in enumerate(c["bits"][10 * k:10 * k + 8])) for k in range(n)]
        c["eom"] = [c["bits"][10 * k + 8] for k in range(n)]
        c["ack"] = [c["bits"][10 * k + 9] for k in range(n)]
        c["complete"] = complete
        self.frames.append(c)
        self.cur = None

    def step(self, line: int) -> None:
        t = self.t
        if self.prev == 1 and line == 0:  # falling edge
            if self.cur is not None:
                self.cur["falls"].append(t)
                nb = len(self.cur["bits"])
                if nb % 10 == 9:  # this is the ACK bit of a block
                    hdr = sum(b << (7 - i) for i, b in enumerate(self.cur["bits"][:8]))
                    dest = hdr & 0xF
                    mine = dest == self.addr and dest != 0xF and self.online
                    rej = dest == 0xF and self.reject
                    if mine or rej:
                        self.drive_until = t + ACK_LOW
                        self.cur["driven"].add(nb)
            self.fall = t
        elif self.prev == 0 and line == 1:  # rising edge
            low = t - self.fall
            self.rises.append(t)
            if within(low, START_LOW):
                if self.cur is not None and self.cur["bits"]:
                    self._finish(False)
                self.cur = {"start_fall": self.fall, "start_low": low, "bits": [], "lows": [],
                            "falls": [], "driven": set()}
            elif self.cur is not None:
                self.cur["lows"].append(low)
        if self.cur is not None and self.fall is not None and t - self.fall == SAMPLE and self.fall != self.cur["start_fall"]:
            self.cur["bits"].append(line)
            nb = len(self.cur["bits"])
            if nb % 10 == 0 and self.cur["bits"][nb - 2] == 1:  # ACK bit of the EOM block
                self._finish(True)
        if self.cur is not None and self.fall is not None and line == 1 and t - self.fall == 5 * MS:
            self._finish(False)  # line idle mid-frame: the initiator stopped
        self.prev = line
        self.t += 1


class CecCompetitor:
    """A second initiator that starts its own frame on the same falling edge as Plumb's start bit
    (both saw the line free) and then drives its bits from every falling edge on the line, making
    its own falling edge 2.4 ms after the last one if nobody else does. It wins arbitration when
    it sends a 0 where the other initiator sends a 1."""

    def __init__(self, msg: List[int]):
        self.bits: List[int] = []
        for k, b in enumerate(msg):
            self.bits += [(b >> (7 - i)) & 1 for i in range(8)] + [int(k == len(msg) - 1), 1]
        self.t = 0
        self.prev = 1
        self.idx = -2  # -2 = armed, -1 = start bit, then bit index
        self.drive_until = -1
        self.next_fall = None

    def pulls_low(self) -> bool:
        if self.next_fall is not None and self.t >= self.next_fall:
            return True
        return self.t < self.drive_until

    def step(self, line: int) -> None:
        t = self.t
        if self.prev == 1 and line == 0 and self.idx < len(self.bits):
            self.idx += 1
            if self.idx == -1:
                self.drive_until = t + int(3.7 * MS)
                self.next_fall = t + int(4.5 * MS)
            elif self.idx < len(self.bits):
                self.drive_until = t + (int(0.6 * MS) if self.bits[self.idx] else int(1.5 * MS))
                self.next_fall = t + int(2.4 * MS) if self.idx + 1 < len(self.bits) else None
            else:
                self.next_fall = None
        self.prev = line
        self.t += 1


async def run_bus(h, cycles: int, devices: list, pushes=None, until_idle_after: Optional[int] = None) -> List[int]:
    """Run the chip with the CEC line on uio[0]: line = 0 if Plumb (uio_oe[0]) or any device
    pulls low. `pushes` = {cycle: byte} streamed into lane 2's FIFO in live mode. Returns the
    line level per cycle. Checks the pad never drives high."""
    ui = {}
    for at, byte in (pushes or {}).items():
        for k, v in enumerate(encode_stream_spi_word_cycles(make_host_rx_cmd(2, byte), 0)):
            ui[at + k] = v
    line = 1
    wave: List[int] = []
    for c in range(cycles):
        _, uio_o, uio_oe = await h.step(1, ui.get(c, 0), line)
        assert (uio_o & 1) == 0, f"CEC open-drain violation at cycle {c}: the pad drove the line high"
        assert (uio_oe & 0xE) == 0, "uio[3:1] must stay undriven"
        low = bool(uio_oe & 1)
        for d in devices:
            low = d.pulls_low() or low
        line = 0 if low else 1
        for d in devices:
            d.step(line)
        wave.append(line)
    return wave


def check_frame_timing(f: dict, log) -> None:
    """Spec windows for every bit of a frame the follower recorded (bits it drove itself are
    skipped for the low time)."""
    assert within(f["start_low"], START_LOW), f"start bit low {f['start_low']} cycles"
    falls = f["falls"]
    assert within(falls[0] - f["start_fall"], START_PERIOD), f"start bit period {falls[0] - f['start_fall']}"
    for a, b in zip(falls, falls[1:]):
        assert within(b - a, BIT_PERIOD), f"bit period {b - a} cycles"
    for i, (bit, low) in enumerate(zip(f["bits"], f["lows"])):
        if i in f["driven"]:
            continue
        rng = ONE_LOW if bit else ZERO_LOW
        assert within(low, rng), f"bit {i} = {bit} low for {low} cycles, spec {rng}"


def load_cec(h):
    return h.load_pasm(2, "blind_cec.pasm")


@cocotb.test()
async def test_20_cec_directed_ack_and_streamed_broadcast(dut):
    """Two CEC frames from initiator 4 (Playback 1). (1) <Image View On> 0x40 0x04 to the TV
    (address 0), which acknowledges both blocks: status 0x04. (2) <Report Physical Address>
    broadcast 0x4F 0x84 0x10 0x00 0x04 (5 blocks, the 5th byte streamed while the frame runs);
    nobody rejects it (ACK bits read 1): status 0x04. Checks every bit's timing against the
    spec windows, the exact cycle counts of INTERFACE.md, EOM only on the last block, the
    signal free time (>= 7 bit periods) between the frames, and the open-drain pad."""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = BatchedLockstepHarness(dut)
    try:
        await h.reset()
        await load_cec(h)
        await h.send_cmd(make_stream_en_cmd(True))
        for b in (0x40, 0x04):
            await h.send_cmd(make_host_rx_cmd(2, b))
        await h.send_cmd(make_lane_en_cmd(0b0100))
        tv = CecFollower(0)
        tuner = CecFollower(3)  # another device on the bus, not addressed
        # frame 1: free time ~17.2 ms + start 4.5 ms + 2 blocks of 24 ms, + margin
        wave1 = await run_bus(h, 870_000 + 227_355 + 20 * 119_830 + 10_000, [tv, tuner])
        st1 = await h.read_host_tx(2)
        assert st1 == 0x04, f"status after frame 1: 0x{st1:02x}"
        assert len(tv.frames) == 1 and len(tuner.frames) == 1
        f1 = tv.frames[0]
        assert f1["complete"] and f1["blocks"] == [0x40, 0x04], f"TV decoded {f1}"
        assert f1["eom"] == [0, 1] and f1["ack"] == [0, 0], f"EOM {f1['eom']} ACK {f1['ack']}"
        assert tuner.frames[0]["blocks"] == [0x40, 0x04] and tuner.frames[0]["ack"] == [0, 0]
        check_frame_timing(f1, dut._log)
        # exact numbers promised in INTERFACE.md
        assert f1["start_low"] == 182_541 and f1["falls"][0] - f1["start_fall"] == 227_355
        lows = {b: sorted(set(l for i, (bb, l) in enumerate(zip(f1["bits"], f1["lows"])) if bb == b and i not in f1["driven"])) for b in (0, 1)}
        assert lows == {0: [75_013], 1: [29_953]}, f"low times {lows}"
        periods = sorted(set(b - a for a, b in zip(f1["falls"], f1["falls"][1:])))
        assert all(119_820 <= p <= 119_827 for p in periods), f"periods {periods}"
        first_fall = f1["start_fall"]
        assert first_fall >= 7 * 120_000, f"start bit {first_fall} cycles after enable: no signal free time"
        end1 = len(wave1)

        # frame 2: broadcast, 5 blocks; bytes 0..3 now, byte 4 streamed once byte 0 is taken
        msg2 = [0x4F, 0x84, 0x10, 0x00, 0x04]
        pushes = {100 + 200 * i: b for i, b in enumerate(msg2[:4])}
        pushes[2_000] = msg2[4]
        wave2 = await run_bus(h, 870_000 + 227_355 + 50 * 119_830 + 10_000, [tv, tuner], pushes)
        st2 = await h.read_host_tx(2)
        assert st2 == 0x04, f"status after frame 2: 0x{st2:02x}"
        assert len(tv.frames) == 2, f"{len(tv.frames)} frames"
        f2 = tv.frames[1]
        assert f2["complete"] and f2["blocks"] == msg2, f"TV decoded {f2['blocks']}"
        assert f2["eom"] == [0, 0, 0, 0, 1] and f2["ack"] == [1] * 5, f"EOM {f2['eom']} ACK {f2['ack']}"
        check_frame_timing(f2, dut._log)
        # signal free time between the frames: line high from frame 1's last rise to frame 2's start
        last_rise1 = max(r for r in tv.rises if r < f2["start_fall"])
        free = f2["start_fall"] - last_rise1
        assert free >= 7 * 2.4 * MS, f"signal free time {free / MS:.2f} ms"
        dut._log.info(
            f"PASS test_20_cec: 0x40 0x04 ACKed (status 0x{st1:02x}), broadcast 4F 84 10 00 04 "
            f"accepted (status 0x{st2:02x}), free time {free / MS:.2f} ms, periods {periods} "
            f"({h.cycle} cycles)"
        )
    finally:
        h.close()


@cocotb.test()
async def test_21_cec_nack_free_time_and_arbitration(dut):
    """(1) 0x45 0x04 to address 5, which is absent: the header's ACK bit reads 1 (NACK), the
    program stops after the header block (EOM 0) with status 0x03 and drops the queued 0x04.
    Before it, another device holds the line low for 1 ms shortly after the message is
    queued: the start bit must wait >= 7 bit periods after that. (2) Arbitration: initiator 3
    starts 0x30 0x36 (<Standby> to the TV) on the same edge as Plumb's 0x40 0x04. Bit 1 of the
    header is 0 for it and 1 for Plumb: Plumb must read back 0, stop driving and report 0x01,
    and the TV must receive initiator 3's frame intact and acknowledge it."""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = BatchedLockstepHarness(dut)
    try:
        await h.reset()
        await load_cec(h)
        await h.send_cmd(make_stream_en_cmd(True))
        for b in (0x45, 0x04):
            await h.send_cmd(make_host_rx_cmd(2, b))
        await h.send_cmd(make_lane_en_cmd(0b0100))
        tv = CecFollower(0)

        class Glitch:  # someone else's 1 ms low at 5 ms
            def __init__(self):
                self.t = 0

            def pulls_low(self):
                return 5 * MS <= self.t < 6 * MS

            def step(self, line):
                self.t += 1

        wave = await run_bus(h, 6 * MS + 870_000 + 227_355 + 10 * 119_830 + 210_000, [tv, Glitch()])
        st = await h.read_host_tx(2)
        assert st == 0x03, f"status after NACKed header: 0x{st:02x}"
        assert len(tv.frames) == 1, f"{len(tv.frames)} frames"
        f = tv.frames[0]
        assert f["blocks"] == [0x45] and f["eom"] == [0] and f["ack"] == [1] and not f["complete"], f"{f}"
        check_frame_timing(f, dut._log)
        free = f["start_fall"] - 6 * MS
        assert free >= 7 * 2.4 * MS, f"start bit only {free / MS:.2f} ms after the line was released"
        falls = [t for t in range(1, len(wave)) if wave[t - 1] == 1 and wave[t] == 0]
        assert len(falls) == 1 + 1 + 10, f"{len(falls)} falling edges: expected glitch + start + 10 bits"

        # frame 2: arbitration. The FIFO must be empty (0x04 dropped), else 0x04 would be the header.
        for b in (0x40, 0x04):
            await h.send_cmd(make_host_rx_cmd(2, b))
        comp = CecCompetitor([0x30, 0x36])
        tv2 = CecFollower(0)
        cycles = 870_000 + 227_355 + 20 * 120_000 + 300_000
        line = 1
        plumb_falls = []
        prev_oe = 0
        for c in range(cycles):
            _, uio_o, uio_oe = await h.step(1, 0, line)
            assert (uio_o & 1) == 0
            oe = uio_oe & 1
            if oe and not prev_oe:
                plumb_falls.append(c)
            prev_oe = oe
            low = bool(oe) | comp.pulls_low() | tv2.pulls_low()
            line = 0 if low else 1
            comp.step(line)
            tv2.step(line)
        st2 = await h.read_host_tx(2)
        assert st2 == 0x01, f"status after losing arbitration: 0x{st2:02x}"
        assert len(tv2.frames) == 1, f"{len(tv2.frames)} frames"
        g = tv2.frames[0]
        assert g["complete"] and g["blocks"] == [0x30, 0x36] and g["ack"] == [0, 0], f"winner's frame {g}"
        # Plumb drove the start bit and header bits 0 and 1 only (bit 1 it lost), nothing after
        assert len(plumb_falls) == 3, f"Plumb drove {len(plumb_falls)} times after losing"
        dut._log.info(
            f"PASS test_21_cec: NACK -> 0x{st:02x}, free time {free / MS:.2f} ms after a glitch, "
            f"arbitration lost at header bit 1 -> 0x{st2:02x}, winner 0x30 0x36 ACKed ({h.cycle} cycles)"
        )
    finally:
        h.close()
