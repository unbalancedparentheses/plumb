"""Host + far-end driver for the USB PD blind-trial checker.

Works on anything with an async `step(rst_n, ui_in, uio_in) -> (uo_out, uio_out, uio_oe)`: the
cocotb `LockstepHarness` (RTL in lockstep with Lean) or the fake chip of `selftest_host_flow.py`.
Everything about the chip used here comes from INTERFACE.md (pins, lanes, host protocol, the
documented streaming window and reply-status codes); the wire is judged by `pd_sink`.
"""

from __future__ import annotations

import os
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "firmware"))

import pd_spec as S  # noqa: E402
import pd_sink as K  # noqa: E402
from rp2350_loader import (  # noqa: E402
    encode_spi_word_cycles,
    encode_stream_spi_word_cycles,
    make_host_rx_cmd,
    make_imem_cmd,
    make_in_xbar_cmd,
    make_lane_en_cmd,
    make_readback_lane_cmd,
    make_stream_en_cmd,
)

PROGRAMS = {  # lane -> program, as INTERFACE.md names them
    1: "blind_usb_power_delivery_sop.pasm",
    2: "blind_usb_power_delivery_phy.pasm",
    3: "blind_usb_power_delivery.pasm",
    0: "blind_usb_power_delivery_rx.pasm",
}

# INTERFACE.md timing (cycles), checked on the pins as claims of the interface.
IF_BIT = 166
IF_HALF = 83
IF_T0 = (34, 35, 36)
IF_DRIVE_BEFORE_T0 = 28
IF_RELEASE_LOW = 104  # after the trailing edge, when it leaves CC low
IF_RELEASE_HIGH = 268  # after the trailing edge, when it leaves CC high (fall at +166)

REPLY_GAP = 1300  # reply's first edge this long after CC release (>= tInterFrameGap from EOP)
NO_REPLY_WAIT = 52_100  # INTERFACE.md: wait 52,000 cycles after our frame if no reply
REPLY_TAIL = 700  # INTERFACE.md: reply end + 600 cycles before cfg_mode
TX_TAIL = 1500  # idle after release in TX-only frames (> tInterFrameGap)

# What lane 0 reports for each far-end reply (INTERFACE.md "GoodCRC reception").
def expected_status(mode: str, msg_id: int) -> int:
    if mode in ("good", "not_goodcrc"):
        return (msg_id << 1) | 0
    if mode == "bad_id":
        return ((msg_id + 1) & 7) << 1
    if mode == "bad_role":
        return (msg_id << 1) | 1
    return 0xFF  # bad_crc, invalid_5b, truncated, long, none


def host_accepts(status: int, msg_id: int) -> bool:
    """The host's half of the GoodCRC check (INTERFACE.md): the chip checked CRC, length and
    EOP; the host compares MessageID and requires Port Power Role 0 (sink)."""
    return status != 0xFF and status <= 0x0F and (status >> 1) == msg_id and (status & 1) == 0


@dataclass
class FrameResult:
    msg: bytes
    sink: K.SinkResult
    base: int
    t0_rel: Optional[int]
    status: Optional[int] = None
    frames_sent: Optional[int] = None
    interface_errors: List[str] = field(default_factory=list)
    pin_errors: List[str] = field(default_factory=list)
    push_windows: List[Tuple[int, int, int]] = field(default_factory=list)
    reply_info: Optional[dict] = None


class PdHost:
    def __init__(self, step: Callable, log: Callable[[str], None] = print):
        self._step = step
        self.log = log
        self.cycle = 0
        self.lanes_running = False
        self.rx_enabled = False
        self.prev_trailing: Optional[int] = None
        self.n_frames = 0  # frames queued since the lanes were enabled

    async def step(self, rst_n: int, ui: int, uio_in: int):
        out = await self._step(rst_n, ui, uio_in)
        self.cycle += 1
        return out

    async def cmd(self, word: int) -> int:
        uo = 0
        for ui in encode_spi_word_cycles(word):
            uo, _, _ = await self.step(1, ui, 0)
        return uo

    async def load(self, lane: int, words: List[int]) -> None:
        for addr, inst in enumerate(words):
            await self.cmd(make_imem_cmd(lane, addr, inst))

    async def read_host_tx(self, lane: int) -> int:
        await self.cmd(make_readback_lane_cmd(lane))
        uo, _, _ = await self.step(1, 0x80, 0)
        return uo

    async def setup(self, programs: Dict[int, List[int]], rx: bool) -> None:
        for lane in (1, 2, 3) + ((0,) if rx else ()):
            await self.load(lane, programs[lane])
        if rx:
            for log_in in (4, 5, 6, 7):
                await self.cmd(make_in_xbar_cmd(log_in, 8))
        await self.cmd(make_stream_en_cmd(True))
        self.rx_enabled = rx

    async def send_frame(self, msg: bytes, reply: Optional[str] = None, reply_ui: float = 166.0,
                         expect_power_role: int = 1) -> FrameResult:
        """Queue one message, stream the rest inside the documented window, watch CC, answer
        with a GoodCRC per `reply` (None: no reception requested) and collect the status."""
        n = len(msg)
        assert 2 <= n <= 123
        msg_id = S.parse_header(int.from_bytes(msg[:2], "little"))["msg_id"]
        # --- queue N and bytes 0..2 in cfg_mode (no frame is on the wire) ---
        await self.cmd(make_host_rx_cmd(3, n))
        for b in msg[:3]:
            await self.cmd(make_host_rx_cmd(3, b))
        if reply is not None:
            assert self.rx_enabled
            await self.cmd(make_host_rx_cmd(1, 0x00))
        if not self.lanes_running:
            await self.cmd(make_lane_en_cmd(0b1111 if self.rx_enabled else 0b1110))
            self.lanes_running = True

        self.n_frames += 1
        base = self.cycle
        trace: List[Tuple[int, int]] = []
        sched: Dict[int, int] = {}
        reply_wave: List[int] = []
        reply_at = None
        t0 = None
        release = None
        end = None
        res = FrameResult(msg=msg, sink=None, base=base, t0_rel=None)
        bits_total = 84 + 10 * n + 45
        limit = 40 + IF_BIT * (bits_total + 2) + 2000
        c = 0
        prev = (0, 0)
        while end is None or c < end:
            ui = sched.get(c, 0)
            uio_in = 0
            if reply_at is not None and 0 <= c - reply_at < len(reply_wave):
                uio_in = reply_wave[c - reply_at]
            uo, uio_out, uio_oe = await self.step(1, ui, uio_in)
            lvl, oe = uio_out & 1, uio_oe & 1
            trace.append((lvl, oe))
            if (uio_oe & 0xFE) or (uio_out & 0x0E) or uo:
                if len(res.pin_errors) < 5:
                    res.pin_errors.append(f"cycle {base + c}: uo_out=0x{uo:02x} uio_out=0x{uio_out:02x} "
                                          f"uio_oe=0x{uio_oe:02x} (only uio[0] may be used)")
            if t0 is None and oe and lvl == 1 and prev == (0, 1):
                t0 = c
                for k in range(3, n):
                    start = t0 + IF_BIT * (68 + 10 * k)
                    lo = t0 + IF_BIT * (53 + 10 * k) + 100
                    hi = t0 + IF_BIT * (83 + 10 * k)
                    words = encode_stream_spi_word_cycles(make_host_rx_cmd(3, msg[k]))
                    assert lo <= start and start + len(words) <= hi
                    for i, w in enumerate(words):
                        sched[start + i] = w
                    res.push_windows.append((k, base + start, base + start + len(words)))
            if release is None and prev[1] == 1 and oe == 0:
                release = c
                if reply is None:
                    end = c + TX_TAIL
                elif reply == "none":
                    end = c + NO_REPLY_WAIT
                else:
                    lead = 40
                    reply_wave, info = K.goodcrc_reply(msg_id, reply, ui=reply_ui, lead=lead)
                    reply_at = c + REPLY_GAP - lead - 20  # goodcrc_reply drives 20 cycles before bit 0
                    end = reply_at + len(reply_wave) + REPLY_TAIL
                    res.reply_info = info
            prev = (lvl, oe)
            c += 1
            if release is None and c > limit:
                res.interface_errors.append(f"CC not released {limit} cycles after the frame was queued")
                break
        res.t0_rel = t0
        sink = K.analyze(trace, base=base, expect_power_role=expect_power_role)
        res.sink = sink
        self._interface_checks(res, n)
        if t0 is not None and self.prev_trailing is not None and sink.first_edge is not None:
            gap = sink.first_edge - self.prev_trailing
            if gap < S.T_INTERFRAME_GAP:
                sink.add(sink.first_edge, "tInterFrameGap", f"only {gap} cycles since the last frame")
        self.prev_trailing = sink.trailing_edge
        if reply is not None:
            res.status = await self.read_host_tx(0)
        res.frames_sent = await self.read_host_tx(2)
        return res

    def _interface_checks(self, res: FrameResult, n: int) -> None:
        """INTERFACE.md's own timing claims, checked separately from the spec rules."""
        s, e = res.sink, res.interface_errors
        if res.t0_rel is None:
            e.append("no first rising edge")
            return
        t0 = res.base + res.t0_rel
        if res.t0_rel not in (33,) + IF_T0 + (37,):
            e.append(f"t0 = {res.t0_rel} cycles after the lanes ran, INTERFACE.md says 34..36")
        if s.drive_start != t0 - IF_DRIVE_BEFORE_T0:
            e.append(f"CC driven at t0{s.drive_start - t0:+d}, INTERFACE.md says t0-28")
        off = [x for x in s.edges if (x - t0) % IF_HALF]
        if off:
            e.append(f"{len(off)} edges off the 83-cycle grid, first at cycle {off[0]}")
        B = 84 + 10 * n + 45
        if s.trailing_edge != t0 + IF_BIT * B:
            e.append(f"trailing edge at {s.trailing_edge}, INTERFACE.md says t0+166*{B} = {t0 + IF_BIT * B}")
        elif s.release is not None:
            want = IF_RELEASE_LOW if s.final_fall == s.trailing_edge else IF_RELEASE_HIGH
            if s.release - s.trailing_edge != want:
                e.append(f"released {s.release - s.trailing_edge} after the trailing edge, INTERFACE.md says {want}")
            if s.final_fall is None:
                e.append("CC never went low after the trailing edge")
            elif s.final_fall != s.trailing_edge and s.final_fall - s.trailing_edge != IF_BIT:
                e.append("high hold after the trailing edge is not 166 cycles")


# --- Scenarios (shared by the cocotb test and the fake-chip dry run) ---------------------------

PDOS = [
    S.fixed_pdo(5000, 3000, dual_role_data=1, usb_comm=1),
    S.fixed_pdo(9000, 3000),
    S.fixed_pdo(12000, 3000),
    S.fixed_pdo(15000, 3000),
    S.fixed_pdo(20000, 5000),
    S.variable_pdo(21000, 5000, 3000),
    S.pps_apdo(21000, 3300, 5000),
]


def source_caps(n_pdos: int, msg_id: int) -> bytes:
    return S.message_bytes(S.make_header(1, n_pdos, msg_id, 1, 1), PDOS[:n_pdos])


def control(msg_type: int, msg_id: int) -> bytes:
    return S.message_bytes(S.make_header(msg_type, 0, msg_id, 1, 1))


def tx_messages() -> List[Tuple[str, bytes]]:
    """Source_Capabilities with 1..7 PDOs and a few source control messages, MessageID counting
    0..7 and wrapping as a real source's would."""
    out: List[Tuple[str, bytes]] = []
    mid = 0
    for n in range(1, 8):
        out.append((f"Source_Capabilities x{n} PDO", source_caps(n, mid)))
        mid = (mid + 1) & 7
    for t in (3, 6, 4, 13, 8):  # Accept, PS_RDY, Reject, Soft_Reset, Get_Sink_Cap
        out.append((S.CONTROL_TYPES[t], control(t, mid)))
        mid = (mid + 1) & 7
    return out


# (label, message, reply mode, reply bit time in cycles)
RX_CASES = [
    ("good GoodCRC, 300 kbit/s", lambda: source_caps(1, 0), "good", 166.0),
    ("good GoodCRC, 330 kbit/s", lambda: control(3, 1), "good", 151.6),
    ("good GoodCRC, 270 kbit/s", lambda: source_caps(4, 2), "good", 185.0),
    ("good GoodCRC, fractional 300 kbit/s", lambda: control(6, 7), "good", 166.67),
    ("GoodCRC with a corrupted CRC", lambda: control(6, 3), "bad_crc", 166.0),
    ("GoodCRC with an invalid 5b code", lambda: control(4, 4), "invalid_5b", 166.0),
    ("GoodCRC cut off before EOP", lambda: control(13, 5), "truncated", 166.0),
    ("reply with a data object (not 2 bytes)", lambda: control(8, 6), "long", 166.0),
    ("GoodCRC with the wrong MessageID", lambda: source_caps(2, 1), "bad_id", 166.0),
    ("GoodCRC from a source (Port Power Role 1)", lambda: control(3, 2), "bad_role", 166.0),
    ("no GoodCRC at all", lambda: control(3, 0), "none", 166.0),
    ("Accept instead of GoodCRC (type not checked on chip)", lambda: control(6, 5), "not_goodcrc", 166.0),
]


def check_frame(label: str, r: FrameResult, expect_count: int, log) -> List[str]:
    errs: List[str] = []
    if not r.sink.ok:
        errs.append(f"{label}: spec violations on CC:\n{r.sink.report()}")
    if r.sink.msg != r.msg:
        errs.append(f"{label}: sink decoded {r.sink.msg.hex() if r.sink.msg else None}, host sent {r.msg.hex()}")
    errs += [f"{label}: interface: {x}" for x in r.interface_errors]
    errs += [f"{label}: pins: {x}" for x in r.pin_errors]
    if r.frames_sent != expect_count & 0xFF:
        errs.append(f"{label}: lane 2 HOST_TX = {r.frames_sent}, expected {expect_count} frames sent")
    s = r.sink
    log(f"{label}: {len(r.msg)} bytes {r.msg.hex()} | t0=+{r.t0_rel} preamble={s.preamble_len} "
        f"{s.ordered_set} crc_ok={s.crc_ok} trailing@{s.trailing_edge} "
        f"{'high-hold' if s.final_fall != s.trailing_edge else 'low'} release@{s.release} "
        f"streamed={len(r.push_windows)} violations={len(s.violations)}")
    return errs


async def run_tx_suite(host: PdHost, log) -> List[str]:
    errs: List[str] = []
    for label, msg in tx_messages():
        r = await host.send_frame(msg)
        errs += check_frame(label, r, host.n_frames, log)
    return errs


async def run_rx_suite(host: PdHost, log) -> List[str]:
    errs: List[str] = []
    for label, mk, mode, ui in RX_CASES:
        msg = mk()
        mid = S.parse_header(int.from_bytes(msg[:2], "little"))["msg_id"]
        r = await host.send_frame(msg, reply=mode, reply_ui=ui)
        errs += check_frame(label, r, host.n_frames, log)
        want = expected_status(mode, mid)
        accepted = host_accepts(r.status, mid)
        log(f"    reply={mode} ui={ui}: lane 0 status 0x{r.status:02x} (expected 0x{want:02x}), "
            f"host {'accepts' if accepted else 'rejects'}")
        if r.status != want:
            errs.append(f"{label}: lane 0 status 0x{r.status:02x}, expected 0x{want:02x}")
        if accepted != (mode in ("good", "not_goodcrc")):
            errs.append(f"{label}: host {'accepts' if accepted else 'rejects'} the reply")
    return errs
