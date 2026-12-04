"""
Blind protocol trial: DALI control device (`firmware/programs/blind_dali.pasm`, lane 2, uio[0]).

Run: make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_dali

The chip runs in lockstep with the Lean golden model (`LockstepHarness`). The far end is an
independent DALI control gear model on the wired-AND line uio[0] (idle high): it decodes the
chip's forward frames from the line level alone (Manchester, 1200 bit/s, MSB first), checks every
edge against the half-bit grid, and answers with a backward frame after a chosen settling time and
at a chosen half-bit length (DALI allows +-10 %). The interface is docs/blind-trial/dali/INTERFACE.md.
"""

from __future__ import annotations

from typing import List, Optional

import cocotb
from cocotb.clock import Clock

from test_plumb import LockstepHarness
from rp2350_loader import make_host_rx_cmd, make_lane_en_cmd

US = 50                      # cycles per microsecond at 50 MHz
TE = 1_000_000 / 2400 * US   # DALI half bit, 416.67 us = 20,833.3 cycles
TE_CHIP = 20_833             # the program's half bit (INTERFACE.md)
LANE = 2

ST_ABORT_MAX, ST_NONE, ST_OK, ST_FERR = 0x08, 0x09, 0x0A, 0x0E


def manchester(bits: List[int], te: float) -> List[int]:
    """Line levels (1 = idle/high) of a Manchester bit sequence, `te` cycles per half bit."""
    out: List[int] = []
    t = 0.0
    for b in bits:
        for level in (1 - b, b):
            t += te
            out += [level] * (round(t) - len(out))
    return out


class DaliGear:
    """Control gear on the bus. Decodes a forward frame: the start is a falling edge from idle;
    each half bit is sampled in its middle; a bit is valid when its halves differ, its value is
    the second half; two idle halves end the frame. Then, if `reply` is set, it sends a backward
    frame (start bit + 8 bits) `settle_us` after the end of the forward frame's last bit, with
    half bits of `te` cycles. `bad_reply` sends a frame whose 4th data bit has no mid-bit edge."""

    def __init__(self, reply: Optional[int] = None, settle_us: float = 8000, te: float = TE,
                 bad_reply: bool = False):
        self.reply, self.settle, self.te, self.bad = reply, settle_us * US, te, bad_reply
        self.t = 0
        self.wave: List[int] = []
        self.start: Optional[int] = None
        self.frames: List[dict] = []
        self.drive: List[int] = []
        self.drive_at = -1

    def level(self) -> int:
        k = self.t - self.drive_at
        return self.drive[k] if 0 <= k < len(self.drive) else 1

    def step(self, bus: int) -> None:
        self.wave.append(bus)
        t = self.t
        if self.start is None:
            if t > 0 and self.wave[t - 1] == 1 and bus == 0 and not (0 <= t - self.drive_at < len(self.drive) + 1):
                self.start = t
        else:
            # decide once two idle halves after the last bit are in
            nh = (t - self.start) / TE
            if nh >= 2 and round(nh) % 2 == 0 and abs(nh - round(nh)) < 0.5 / TE:
                k = round(nh) // 2 - 1          # bit k just finished
                h1 = self.wave[self.start + round((2 * k + 0.5) * TE)]
                h2 = self.wave[self.start + round((2 * k + 1.5) * TE)]
                if h1 == 1 and h2 == 1:
                    self.finish(k)
        self.t += 1

    def finish(self, nbits: int) -> None:
        s = self.start
        bits, ok = [], True
        for k in range(nbits):
            h1 = self.wave[s + round((2 * k + 0.5) * TE)]
            h2 = self.wave[s + round((2 * k + 1.5) * TE)]
            if h1 == h2:
                ok = False
            bits.append(h2)
        end = s + round(2 * nbits * TE)
        edges = [t for t in range(s, end + 2 * round(TE)) if self.wave[t] != self.wave[t - 1]]
        # the chip's grid is 20,833 cycles per half bit (INTERFACE.md), 0.0016 % off 2400 Hz
        off = [min((t - s) % TE_CHIP, TE_CHIP - (t - s) % TE_CHIP) for t in edges]
        frame = {"start": s, "end": end, "bits": bits, "ok": ok and bits[:1] == [1],
                 "grid_err": max(off), "edges": edges}
        data = bits[1:]
        frame["value"] = sum(b << (len(data) - 1 - i) for i, b in enumerate(data))
        frame["nbits"] = len(data)
        self.frames.append(frame)
        self.start = None
        if self.reply is not None and frame["ok"]:
            bf = [1] + [(self.reply >> (7 - i)) & 1 for i in range(8)]
            w = manchester(bf, self.te)
            if self.bad:  # bit 4 (data bit 3): hold its first-half level through the second half
                a = round(2 * 4 * self.te)
                w[a:round(a + 2 * self.te)] = [w[a]] * (round(a + 2 * self.te) - a)
            self.drive = w
            self.drive_at = end + round(self.settle)


async def dali_txn(h: LockstepHarness, frame: List[int], gear: DaliGear, cycles: int,
                   push: Optional[List[int]] = None) -> tuple:
    """Push C and the frame bytes (or `push` verbatim), run the wired-AND bus for `cycles`,
    then read the status, push the fetch byte and read the data byte."""
    for b in (push if push is not None else [len(frame)] + frame):
        await h.send_cmd(make_host_rx_cmd(LANE, b))
    bus = 1
    for _ in range(cycles):
        _, uio_out, uio_oe = await h.step(1, 0x00, bus)
        assert (uio_out & 1) == 0, "open-drain violation: the chip drove the DALI line high"
        assert (uio_oe & 0xE) == 0, "the chip drove uio[3:1]"
        chip_low = uio_oe & 1
        bus = 0 if (chip_low or gear.level() == 0) else 1
        gear.step(bus)
    status = await h.read_host_tx(LANE)
    await h.send_cmd(make_host_rx_cmd(LANE, 0x00))
    for _ in range(10):
        await h.step(1, 0x00, 1)
        gear.step(1)
    data = await h.read_host_tx(LANE)
    return status, data


def check_forward(f: dict, frame: List[int]) -> None:
    want = 0
    for b in frame:
        want = (want << 8) | b
    assert f["ok"], f"gear saw a bad forward frame: bits {f['bits']}"
    assert f["nbits"] == 8 * len(frame) and f["value"] == want, (
        f"gear decoded {f['nbits']} bits 0x{f['value']:x}, expected 0x{want:x}")
    # every edge on the program's 20,833-cycle half-bit grid (the final release is 4 cycles
    # early by design); the gear itself sampled at the exact DALI rate
    assert f["grid_err"] <= 5, f"edge {f['grid_err']:.1f} cycles off the half-bit grid"


def t_max(c: int) -> int:
    return round((34_000 + (8 * c + 1) * 833.33) * US)


async def setup(dut) -> LockstepHarness:
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    await h.reset()
    await h.load_pasm(LANE, "blind_dali.pasm")
    await h.send_cmd(make_lane_en_cmd(1 << LANE))
    return h


@cocotb.test()
async def test_dali_01_query_answered(dut):
    """QUERY STATUS broadcast (0xFF 0x90); the gear answers 0xA5 8 ms after the forward frame at
    nominal timing; then QUERY ACTUAL LEVEL to short address 5 ((5<<1)|1, 0xA0) answered 0x00 by a
    fast gear (half bit -10 %) at 10.5 ms, the latest DALI settling time."""
    h = await setup(dut)
    try:
        cases = [([0xFF, 0x90], 0xA5, 8000, TE), ([0x0B, 0xA0], 0x00, 10500, TE * 0.9)]
        for frame, reply, settle, te in cases:
            gear = DaliGear(reply, settle, te)
            st, data = await dali_txn(h, frame, gear, t_max(len(frame)))
            assert len(gear.frames) == 1, f"gear saw {len(gear.frames)} forward frames"
            check_forward(gear.frames[0], frame)
            assert (st, data) == (ST_OK, reply), f"status 0x{st:02x} data 0x{data:02x}, expected answer 0x{reply:02x}"
            dut._log.info(f"forward {[hex(b) for b in frame]} -> backward 0x{data:02x} (te {te:.0f}, {settle} us)")
        dut._log.info(f"PASS test_dali_01_query_answered ({h.cycle} cycles)")
    finally:
        h.close()


@cocotb.test()
async def test_dali_02_slow_gear_early_and_no_answer(dut):
    """A slow gear (half bit +10 %) answering 0xFF (YES) at 5.5 ms, the earliest settling time;
    then a command with no answer (OFF, 0xFF 0x00): status 0x09, data 0x00; then a 24-bit forward
    frame (0xC1 0x00 0x30) with no answer."""
    h = await setup(dut)
    try:
        gear = DaliGear(0xFF, 5500, TE * 1.1)
        st, data = await dali_txn(h, [0xFF, 0x91], gear, t_max(2))
        check_forward(gear.frames[0], [0xFF, 0x91])
        assert (st, data) == (ST_OK, 0xFF), f"status 0x{st:02x} data 0x{data:02x}"
        for frame in ([0xFF, 0x00], [0xC1, 0x00, 0x30]):
            gear = DaliGear(None)
            st, data = await dali_txn(h, frame, gear, t_max(len(frame)))
            assert len(gear.frames) == 1
            check_forward(gear.frames[0], frame)
            assert (st, data) == (ST_NONE, 0x00), f"no answer: status 0x{st:02x} data 0x{data:02x}"
        dut._log.info(f"PASS test_dali_02_slow_gear_early_and_no_answer ({h.cycle} cycles)")
    finally:
        h.close()


@cocotb.test()
async def test_dali_03_framing_error_and_abort(dut):
    """A corrupted backward frame (a data bit with no mid-bit edge, as in a collision) gives
    status 0x0E. Then C = 2 with only one byte pushed: the frame is cut after the address byte,
    the line is released at once (status 0x01), and the next transaction works."""
    h = await setup(dut)
    try:
        gear = DaliGear(0x3C, 8000, TE, bad_reply=True)
        st, _ = await dali_txn(h, [0xFF, 0x90], gear, t_max(2))
        check_forward(gear.frames[0], [0xFF, 0x90])
        assert st == ST_FERR, f"corrupt backward frame: status 0x{st:02x}"

        gear = DaliGear(None)
        st, _ = await dali_txn(h, [0xA5], gear, t_max(2), push=[2, 0xA5])
        assert st == 0x01, f"abort: status 0x{st:02x}"
        f = gear.frames[0] if gear.frames else {}
        assert len(gear.frames) == 1 and f["nbits"] == 8 and f["value"] == 0xA5, f"abort: frame not cut after 1 byte: {f}"
        lows = [t for t in range(len(gear.wave)) if gear.wave[t] == 0]
        assert lows[-1] - gear.frames[0]["start"] < round(19 * TE), "abort: the line was not released"

        gear = DaliGear(0x42, 7000)
        st, data = await dali_txn(h, [0x01, 0x99], gear, t_max(2))
        check_forward(gear.frames[0], [0x01, 0x99])
        assert (st, data) == (ST_OK, 0x42), f"after abort: status 0x{st:02x} data 0x{data:02x}"
        dut._log.info(f"PASS test_dali_03_framing_error_and_abort ({h.cycle} cycles)")
    finally:
        h.close()
