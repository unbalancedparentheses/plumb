"""
Blind trial, PJDL (PJON Padded Jittering Data Link v5.0), implementer's tests.

`firmware/programs/blind_pjdl.pasm` on lane 2 sends PJDL mode-1 frames on `uio[0]` and listens
for the synchronous response. The far end here is an independent model written from the PJDL
v5.0 specification: a receiver that synchronises on sync pads (high 110 us, then a low data
bit), reads bytes LSB first, and answers after the frame by synchronising to the falling edge of
a keep-busy pulse and sending a sync pad followed by the response byte with its own sync pad.
The bus is a single wire with a pull-down: it is high only while someone drives it high.

Everything runs in lockstep with the Lean model (`LockstepHarness`). Timing is checked against
the spec's tolerances, and the cycle-exact numbers in docs/blind-trial/pjdl/INTERFACE.md are
checked exactly.
"""

from __future__ import annotations

import math
from typing import List, Optional, Tuple

import cocotb
from cocotb.clock import Clock

from test_plumb import LockstepHarness
from rp2350_loader import (
    encode_stream_spi_word_cycles,
    make_host_rx_cmd,
    make_lane_en_cmd,
    make_stream_en_cmd,
)

US = 50  # cycles per microsecond at 50 MHz
# PJDL v5.0 mode 1: pad 110 us, data 44 us, keep busy 11 us; tolerances (exclusive)
PAD_US, DATA_US, KEEP_US = 110, 44, 11
PAD_TOL = (-5, 17)
DATA_TOL = (-5, 17)
KEEP_TOL = (-5, 10)
LANE = 2


def within(cycles: int, nominal_us: float, tol: Tuple[int, int]) -> bool:
    us = cycles / US
    return nominal_us + tol[0] < us < nominal_us + tol[1]


def runs(wave: List[int], start: int, end: int) -> List[Tuple[int, int, int]]:
    """(level, start, length) runs of wave[start:end]."""
    out = []
    t = start
    while t < end:
        lvl = wave[t]
        u = t
        while u < end and wave[u] == lvl:
            u += 1
        out.append((lvl, t, u - t))
        t = u
    return out


def decode_pjdl_frame(wave: List[int], start: int, end: int) -> dict:
    """Independent offline decoder. A sync pad is a high of pad length followed by a low data
    bit. As in a real receiver, the high is timed from the moment the receiver starts looking
    for a pad (the end of the previous byte), so a pad right after a 1 bit is still a pad.
    3 pads in a row are the frame initializer; then each pad is followed by 8 data bits,
    sampled at the middle of each 44 us cell, timed from the pad's falling edge."""
    bit = DATA_US * US
    p = start
    pads: List[int] = []
    out: List[int] = []

    def next_pad(p: int) -> int:
        t = p
        while t < end:
            while t < end and wave[t] == 0:
                t += 1
            rise = t
            while t < end and wave[t] == 1:
                t += 1
            if t < end and t + bit // 2 < len(wave) and within(t - max(rise, p), PAD_US, PAD_TOL) and wave[t + bit // 2] == 0:
                return t
        return -1

    while True:
        f = next_pad(p)
        if f < 0:
            break
        pads.append(f)
        if len(pads) <= 3:
            p = f + bit // 2
            continue
        b = 0
        for i in range(8):
            b |= wave[f + bit // 2 + bit * (i + 1)] << i
        out.append(b)
        p = f + bit * 9
    assert len(pads) >= 3, f"only {len(pads)} sync pads found"
    init = pads[:3]
    for x, y in zip(init, init[1:]):
        gap_us = (y - x) / US
        assert PAD_US + DATA_US - 10 < gap_us < PAD_US + DATA_US + 34, f"initializer pads {gap_us} us apart"
    return {"bytes": out, "pads": pads}


class PjdlFarEnd:
    """Live PJDL receiver and responder (the far end of the wire), clocked once per chip cycle.

    Receives by finding a high run that matches a padding bit, synchronising to its falling
    edge and checking the low data bit at its middle. Counts 3 initializer pads, then reads
    `n_bytes` bytes. Then, if `response` is not None: waits (up to 40 us) for the bus to go high
    and then low (the transmitter's keep-busy pulse; up to 2 pulse lengths), waits `latency`
    cycles and drives sync pad, sync pad, response byte (LSB first), then releases."""

    def __init__(self, n_bytes: int, response: Optional[int], latency: int = 100):
        self.n = n_bytes
        self.response = response
        self.latency = latency
        self.t = 0
        self.prev = 0
        self.rise = None
        self.look_from = 0
        self.state = "pad"
        self.pads = 0
        self.check_at = -1
        self.samples: List[int] = []
        self.bytes: List[int] = []
        self.drive: List[Tuple[int, int]] = []  # [start, end) cycles driven high
        self.wait_deadline = 0
        self.resp_start = None
        self.resp_end = 0

    def driving(self, t: int) -> bool:
        return any(a <= t < b for a, b in self.drive)

    def _plan_response(self, t0: int) -> None:
        pad, bit = PAD_US * US, DATA_US * US
        segs = [(t0, t0 + pad), (t0 + pad + bit, t0 + 2 * pad + bit)]
        b0 = t0 + 2 * (pad + bit)
        for i in range(8):
            if (self.response >> i) & 1:
                segs.append((b0 + i * bit, b0 + (i + 1) * bit))
        self.drive = segs
        self.resp_start = t0
        self.resp_end = b0 + 8 * bit

    def step(self, bus: int) -> None:
        t = self.t
        rising = self.prev == 0 and bus == 1
        falling = self.prev == 1 and bus == 0
        if rising:
            self.rise = t
        st = self.state
        if st == "pad":
            if falling and self.rise is not None and within(t - max(self.rise, self.look_from), PAD_US, PAD_TOL):
                self.check_at = t + DATA_US * US // 2
                self.state = "low"
        elif st == "low":
            if t == self.check_at:
                if bus != 0:
                    self.state = "pad"
                else:
                    self.pads += 1
                    if self.pads <= 3:
                        self.state = "pad"
                    else:
                        self.samples = []
                        self.check_at = t + DATA_US * US
                        self.state = "bits"
        elif st == "bits":
            if t == self.check_at:
                self.samples.append(bus)
                if len(self.samples) == 8:
                    self.bytes.append(sum(b << i for i, b in enumerate(self.samples)))
                    if len(self.bytes) == self.n:
                        # end of the last bit, plus some processing time (CRC check)
                        self.state = "done" if self.response is None else "settle"
                        self.check_at = t + DATA_US * US // 2 + 50
                    else:
                        self.state = "pad"
                        self.look_from = t + DATA_US * US // 2  # end of the last bit
                else:
                    self.check_at = t + DATA_US * US
        elif st == "settle":
            if t == self.check_at:
                self.state = "wait_high"
                self.wait_deadline = t + 40 * US
        elif st == "wait_high":
            if bus == 1:
                self.state = "wait_low"
                self.wait_deadline = t + 2 * KEEP_US * US
            elif t >= self.wait_deadline:
                self.state = "lat"
                self.check_at = t + self.latency
        elif st == "wait_low":
            if falling or t >= self.wait_deadline:
                self.state = "lat"
                self.check_at = t + self.latency
        elif st == "lat":
            if t >= self.check_at:
                self._plan_response(t)
                self.state = "done"
        self.prev = bus
        self.t += 1


def host_entries(frame: List[int], t_windows: int) -> List[int]:
    return [len(frame) & 0xFF] + list(frame) + [t_windows]


def spec_windows(n: int) -> int:
    """T from INTERFACE.md for the PJDL response timeout (20 us * N + 13 us)."""
    return 1 + math.ceil((1000 * n + 389) / 834)


async def run_frame(h: LockstepHarness, frame: List[int], t_windows: int, far: PjdlFarEnd,
                    max_cycles: int, tail: int = 3000) -> dict:
    """Pre-load up to 4 FIFO entries, enable lane 2, then stream the rest with the pop times
    of INTERFACE.md (entry i is pushed 100 cycles after entry i-4 was popped). Runs until the
    program has written HOST_TX and the bus has been idle for `tail` cycles."""
    ents = host_entries(frame, t_windows)
    n = len(frame)
    for e in ents[:4]:
        await h.send_cmd(make_host_rx_cmd(LANE, e))
    await h.send_cmd(make_lane_en_cmd(1 << LANE))
    t_en = h.cycle
    wave: List[int] = []
    chip_hi: List[int] = []
    oe: List[int] = []
    bus = 0
    ui_sched: dict = {}
    pending = list(enumerate(ents))[4:]
    t0 = None
    f = None
    idle_since = None
    for c in range(max_cycles):
        ui = ui_sched.pop(c, 0)
        _, uio_out, uio_oe = await h.step(1, ui, bus)
        drv = uio_oe & 1
        lvl = uio_out & 1
        assert (uio_oe & 0xE) == 0, "only uio[0] may be driven"
        if drv and not lvl:
            assert not far.driving(c), f"bus contention at {c}: chip drives low while far end drives high"
        bus = 1 if ((drv and lvl) or far.driving(c)) else 0
        wave.append(bus)
        chip_hi.append(1 if (drv and lvl) else 0)
        oe.append(drv)
        far.step(bus)
        if t0 is None and bus == 1:
            t0 = c
            # pop times (relative to this run): N popped at start, b0 at t0-2,
            # b_k at P_k - 2, T at f + 2; P_k = t0 + 48404 + 25304*(k-1)
            pops = [0, t0 - 2] + [t0 + 48404 + 25304 * (k - 1) - 2 for k in range(1, n)]
            p_last = t0 + 23100 if n == 1 else t0 + 48404 + 25304 * (n - 2)
            f = p_last + 25302
            pops.append(f + 2)
            at = c + 1
            for i, e in pending:
                at = max(at, pops[i - 4] + 100)
                assert i == len(ents) - 1 or at < pops[i], f"cannot stream entry {i} in time"
                for k, v in enumerate(encode_stream_spi_word_cycles(make_host_rx_cmd(LANE, e), 0)):
                    ui_sched[at + k] = v
                at += 64
        resp_end = far.resp_end
        if f is not None and c > f + 10 and c > resp_end and not drv and bus == 0 and far.state in ("done", "pad"):
            idle_since = c if idle_since is None else idle_since
            if c - idle_since > tail:
                break
        else:
            idle_since = None
    got = await h.read_host_tx(LANE)
    return {"wave": wave, "chip_hi": chip_hi, "oe": oe, "t0": t0, "f": f, "t_en": t_en, "host_tx": got}


def check_frame_timing(r: dict, frame: List[int]) -> None:
    """Exact cycle timing promised by INTERFACE.md, and the spec's tolerances."""
    wave, t0, f = r["wave"], r["t0"], r["f"]
    n = len(frame)
    # expected chip waveform from t0 to f
    exp: List[int] = []
    for _ in range(3):
        exp += [1] * 5500 + [0] * 2200
    for k, b in enumerate(frame):
        exp += [1] * 5500 + [0] * 2200
        for i in range(8):
            ln = 2200
            if i == 7:
                ln = 2202 if k == n - 1 else 2204
            exp += [(b >> i) & 1] * ln
    got = r["chip_hi"][t0:t0 + len(exp)]
    assert t0 + len(exp) == f, f"frame end at {t0 + len(exp)}, INTERFACE says f = {f}"
    if got != exp:
        bad = next(i for i, (a, b) in enumerate(zip(got, exp)) if a != b)
        raise AssertionError(f"wire differs from INTERFACE.md timing at t0+{bad}")
    assert all(r["oe"][t0:f]), "bus not driven during the frame"
    assert not r["oe"][f], "bus not released at f"
    # carrier sense: chip starts driving 27,289 cycles after the lane starts (N popped at once)
    first_oe = r["oe"].index(1)
    assert all(v == 0 for v in r["wave"][:first_oe]), "bus not idle before the frame"
    assert first_oe * 1.0 / US > 519, f"carrier sense only {first_oe / US} us"
    # the nominal lengths used are inside the spec's tolerances
    assert within(5500, PAD_US, PAD_TOL)
    assert all(within(n, DATA_US, DATA_TOL) for n in (2200, 2202, 2204))


@cocotb.test()
async def test_pjdl_frame_with_ack(dut):
    """5-byte frame (streamed through the 4-deep FIFO) with 0x00 and 0xFF bytes; the far end
    decodes it and answers PJON ACK (0x06) 100 cycles after the first keep-busy pulse falls;
    the program reports 0x06. Then a 1-byte frame answered 650 cycles (13 us latency) after
    the pulse, so the response starts under the next pulse; reported 0x15."""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(LANE, "blind_pjdl.pasm")
        await h.send_cmd(make_stream_en_cmd(True))
        for frame, resp, lat in (([0x2C, 0x00, 0xFF, 0xA5, 0x3C], 0x06, 100), ([0x81], 0x15, 650)):
            far = PjdlFarEnd(len(frame), resp, lat)
            n = len(frame)
            r = await run_frame(h, frame, spec_windows(n), far, 27_400 + 48_500 + 25_304 * n + 40_000)
            dec = decode_pjdl_frame(r["wave"], r["t0"], r["f"] + 1)
            assert dec["bytes"] == frame, f"offline decoder read {dec['bytes']}"
            assert far.bytes == frame, f"far end read {far.bytes}"
            check_frame_timing(r, frame)
            assert far.resp_start is not None, "far end never answered"
            # keep-busy pulses before the response: 550 cycles high, at L_k + 25
            f = r["f"]
            pulses = [(t, ln) for lvl, t, ln in runs(r["chip_hi"], f, len(r["chip_hi"])) if lvl == 1]
            assert pulses, "no keep-busy pulse"
            for k, (t, ln) in enumerate(pulses):
                assert t == f + 261 + 834 * k + 25 and ln == 550, f"pulse {k} at f+{t - f}, {ln} cycles"
                assert within(ln, KEEP_US, KEEP_TOL)
            assert r["host_tx"] == resp, f"HOST_TX 0x{r['host_tx']:02x}, expected 0x{resp:02x}"
            dut._log.info(f"frame {[hex(b) for b in frame]}: far end OK, {len(pulses)} keep-busy pulse(s), "
                          f"response 0x{resp:02x} read back")
    finally:
        h.close()


@cocotb.test()
async def test_pjdl_no_response_and_no_ack_requested(dut):
    """2-byte frame with T windows and the far end silent: exactly T-1 keep-busy pulses of
    550 cycles, then HOST_TX = 0x00. Then a 1-byte frame with T = 0: the bus is released at
    the end of the frame, no pulse, HOST_TX = 0x00."""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(LANE, "blind_pjdl.pasm")
        await h.send_cmd(make_stream_en_cmd(True))
        frame = [0x55, 0x01]
        t = spec_windows(len(frame))
        far = PjdlFarEnd(len(frame), None)
        r = await run_frame(h, frame, t, far, 27_400 + 48_500 + 25_304 * 2 + 834 * t + 5000)
        check_frame_timing(r, frame)
        assert far.bytes == frame
        f = r["f"]
        pulses = [(s, ln) for lvl, s, ln in runs(r["chip_hi"], f, len(r["chip_hi"])) if lvl == 1]
        assert len(pulses) == t - 1, f"{len(pulses)} keep-busy pulses, expected {t - 1}"
        assert all(ln == 550 for _, ln in pulses)
        last = f + 261 + 834 * (t - 1)
        assert last >= f + 1000 * len(frame) + 650, "listened less than the PJDL response timeout"
        assert r["host_tx"] == 0x00

        frame = [0x7E]
        far = PjdlFarEnd(1, None)
        r = await run_frame(h, frame, 0, far, 27_400 + 48_500 + 5000)
        check_frame_timing(r, frame)
        assert far.bytes == frame
        assert sum(r["chip_hi"][r["f"]:]) == 0 and sum(r["oe"][r["f"]:]) == 0, "bus used after a T=0 frame"
        assert r["host_tx"] == 0x00
        dut._log.info(f"no-response frame: {t - 1} keep-busy pulses then 0x00; T=0 frame: bus released")
    finally:
        h.close()
