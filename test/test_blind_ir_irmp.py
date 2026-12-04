"""
Blind trial ir_irmp (implementer's tests): IR remote-control transmitter.

Lane 0 runs `blind_ir_irmp.pasm` (frame encoder), lane 1 `blind_ir_irmp_mod.pasm` (unit timing and
38 kHz-class carrier). Outputs: `uo_out[4]` demodulated (TSOP-style, low = mark), `uo_out[5]`
modulated carrier. Interface: docs/blind-trial/ir_irmp/INTERFACE.md.

Every cycle is checked in lockstep against the Lean golden model, as in test_plumb.py. IR frames
are long (an NEC frame is 67.5 ms = 3.4 M cycles), so the golden model is fed in batches: the RTL
is stepped one cycle at a time and each cycle's outputs are compared with the golden model's
outputs for the same cycle, but the pipe to `plumb-golden` is flushed once per batch rather than
once per cycle.

The decoder below is independent of the firmware: it works from the public protocol timings
(NEC 9 ms / 4.5 ms / 560 us / 1690 us; Samsung32 4.5 ms / 4.5 ms; Sony SIRC 2.4 ms / 600 us /
1200 us; RC-5 889 us half-bits) with a +/- 10 % tolerance, never from the firmware's unit counts.

Run: make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_ir_irmp
"""

from __future__ import annotations

from typing import List, Optional, Tuple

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

CYC_US = 50  # cycles per microsecond at 50 MHz
DEMOD, CARRIER = 4, 5


class BatchedLockstep(LockstepHarness):
    """LockstepHarness whose `run` feeds plumb-golden in batches (same per-cycle comparison)."""

    async def run(self, ui: List[int], batch: int = 4096) -> List[int]:
        """Step len(ui) cycles with cfg_mode = 0 inputs `ui`; return uo_out per cycle."""
        out: List[int] = []
        for base in range(0, len(ui), batch):
            chunk = ui[base:base + batch]
            if self.proc is not None:
                self.proc.stdin.write("".join(f"1 {u:02x} 00\n" for u in chunk))
                self.proc.stdin.flush()
            rtl: List[Tuple[int, int, int]] = []
            for u in chunk:
                self.dut.rst_n.value = 1
                self.dut.ui_in.value = u & 0xFF
                self.dut.uio_in.value = 0
                await RisingEdge(self.dut.clk)
                await Timer(1, unit="ns")
                rtl.append((int(self.dut.uo_out.value), int(self.dut.uio_out.value), int(self.dut.uio_oe.value)))
            for k, (u, got) in enumerate(zip(chunk, rtl)):
                if self.proc is not None:
                    line = self.proc.stdout.readline().strip()
                    if not line:
                        raise RuntimeError(f"plumb-golden exited at cycle {self.cycle}: {self.proc.stderr.read()}")
                    gold = tuple(int(x, 16) for x in line.split())
                    assert got == gold, (
                        f"LOCKSTEP DIVERGENCE at cycle {self.cycle} (ui_in=0x{u:02x}): "
                        f"RTL {got} vs Lean {gold}"
                    )
                if self.capture is not None:
                    self.capture.append((u & 0xFF, 0, got[0], got[1], got[2]))
                self.cycle += 1
                out.append(got[0])
            if (base // batch) % 256 == 255:
                self.dut._log.info(f"  ... {len(out)} / {len(ui)} cycles")
        return out


async def load_ir(h: BatchedLockstep) -> None:
    await h.reset()
    await h.load_pasm(0, "blind_ir_irmp.pasm")
    await h.load_pasm(1, "blind_ir_irmp_mod.pasm")


def stream_pushes(total: int, pushes: List[Tuple[int, int]]) -> List[int]:
    """ui_in per cycle for `total` cycles with streamed lane-0 FIFO pushes (cycle, byte)."""
    ui = [0] * total
    for at, b in pushes:
        for k, v in enumerate(encode_stream_spi_word_cycles(make_host_rx_cmd(0, b), 0)):
            assert ui[at + k] == 0, "overlapping pushes"
            ui[at + k] = v
    return ui


def runs(bits: List[int]) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []
    for b in bits:
        if out and out[-1][0] == b:
            out[-1] = (b, out[-1][1] + 1)
        else:
            out.append((b, 1))
    return out


def near(cycles: int, us: float, tol: float = 0.10) -> bool:
    return abs(cycles - us * CYC_US) <= tol * us * CYC_US


# ------------------------------------------------------------------------------------------
# Independent far-end model: a decoder working on the demodulated (active-low) receiver output.
# A frame is a list of (mark, space) pairs in cycles, split at spaces longer than 20 ms.
# ------------------------------------------------------------------------------------------

def frames_from_demod(demod: List[int]) -> List[List[Tuple[int, int]]]:
    rl = runs(demod)
    frames: List[List[Tuple[int, int]]] = []
    cur: List[Tuple[int, int]] = []
    i = 0
    while i < len(rl) and rl[i][0] == 1:  # leading idle
        i += 1
    while i < len(rl):
        level, n = rl[i]
        assert level == 0
        space = rl[i + 1][1] if i + 1 < len(rl) else 10 ** 9
        cur.append((n, space))
        if space > 20_000 * CYC_US:
            frames.append(cur)
            cur = []
        i += 2
    if cur:
        frames.append(cur)
    return frames


def decode_pulse_distance(fr, lead_mark_us: float, lead_space_us: float) -> Optional[Tuple[int, int]]:
    """NEC / Samsung32. Returns (nbits, value LSB first) or None."""
    if not (near(fr[0][0], lead_mark_us) and near(fr[0][1], lead_space_us)):
        return None
    val, n = 0, 0
    for mark, space in fr[1:-1]:
        assert near(mark, 560), f"bit mark {mark / CYC_US:.1f} us"
        if near(space, 1690):
            val |= 1 << n
        else:
            assert near(space, 560), f"bit space {space / CYC_US:.1f} us"
        n += 1
    assert near(fr[-1][0], 560), "stop mark"
    return n, val


def decode_nec_repeat(fr) -> bool:
    return len(fr) == 2 and near(fr[0][0], 9000) and near(fr[0][1], 2250) and near(fr[1][0], 560)


def decode_sirc(fr) -> Optional[Tuple[int, int]]:
    """Returns (nbits, value LSB first)."""
    if not near(fr[0][0], 2400):
        return None
    val, n = 0, 0
    spaces = [fr[0][1]] + [s for _, s in fr[1:-1]]
    for (mark, _), space in zip(fr[1:], spaces):
        assert near(space, 600), f"SIRC space {space / CYC_US:.1f} us"
        if near(mark, 1200):
            val |= 1 << n
        else:
            assert near(mark, 600), f"SIRC mark {mark / CYC_US:.1f} us"
        n += 1
    return n, val


def decode_rc5(fr) -> int:
    """Manchester at 889 us half-bits; the line is idle (space) before S1's first half.
    Returns the 14-bit code, S1 first (MSB)."""
    half = 889 * CYC_US
    levels: List[int] = [0]  # S1 first half is a space (1 = IR on below)
    for j, (mark, space) in enumerate(fr):
        for length, lvl in ((mark, 1), (space, 0)):
            if lvl == 0 and j == len(fr) - 1:
                levels += [0] * (len(levels) % 2)  # trailing idle: close the last bit
                continue
            k = round(length / half)
            assert k in (1, 2) and near(length, k * 889), f"RC-5 run of {length / CYC_US:.1f} us"
            levels += [lvl] * k
    levels = levels[:28]
    assert len(levels) == 28, f"RC-5: {len(levels)} half-bits"
    code = 0
    for i in range(14):
        a, b = levels[2 * i], levels[2 * i + 1]
        assert a != b, f"RC-5 bit {i}: no mid-bit transition"
        code = (code << 1) | (1 if (a, b) == (0, 1) else 0)
    return code


def check_carrier(demod: List[int], carrier: List[int], khz: float) -> Tuple[float, float]:
    """The LED pin toggles only during marks, at `khz` +/- 3 %; returns (kHz, duty)."""
    periods, highs = [], []
    rise = None
    for t in range(1, len(carrier)):
        if carrier[t] and demod[t]:
            raise AssertionError(f"carrier on during a space at cycle {t}")
        if carrier[t] and not carrier[t - 1]:
            if rise is not None and demod[rise:t].count(1) == 0:
                periods.append(t - rise)
            rise = t
        if not carrier[t] and carrier[t - 1] and rise is not None:
            highs.append(t - rise)
    periods.sort()
    med = periods[len(periods) // 2]
    f = 50_000.0 / med
    assert abs(f - khz) <= 0.03 * khz, f"carrier {f:.2f} kHz, expected {khz}"
    duty = sorted(highs)[len(highs) // 2] / med
    assert 0.25 <= duty <= 0.5, f"carrier duty {duty:.2f}"
    return f, duty


def rc5_wire_payload(code: int) -> List[int]:
    t = sum(((code >> (13 - i)) & 1) << i for i in range(14))
    return [t & 0xFF, t >> 8]


async def send_frames(dut, pushes: List[Tuple[int, int]], total: int) -> Tuple[List[int], List[int]]:
    """Load both lanes, enable streaming and both lanes, then run `total` cycles while pushing
    `pushes` = [(cycle, byte)] into lane 0's FIFO (streamed, cfg_mode stays 0, so every cycle's
    uo_out is the IR output). Returns the demodulated and carrier pin samples."""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = BatchedLockstep(dut)
    try:
        await load_ir(h)
        await h.send_cmd(make_stream_en_cmd(True))
        await h.send_cmd(make_lane_en_cmd(0b0011))
        uo = await h.run(stream_pushes(total, pushes))
        dut._log.info(f"{h.cycle} cycles in Lean lockstep")
        return [(u >> DEMOD) & 1 for u in uo], [(u >> CARRIER) & 1 for u in uo]
    finally:
        h.close()


def burst(at: int, data: List[int]) -> List[Tuple[int, int]]:
    """Back-to-back pushes (one per 70 cycles) starting at cycle `at`."""
    return [(at + 70 * k, b) for k, b in enumerate(data)]


MS = 1000 * CYC_US


@cocotb.test()
async def test_ir_rc5(dut):
    """Philips RC-5: address 5 command 0x35 toggle 0, then (queued behind it in the FIFO while
    the first frame and its gap go out) address 0 command 0x0C toggle 1."""
    codes = [0b11 << 12 | 0 << 11 | 5 << 6 | 0x35, 0b11 << 12 | 1 << 11 | 0 << 6 | 0x0C]
    pushes = burst(100, [0xCE] + rc5_wire_payload(codes[0])) + burst(20 * MS, [0xCE] + rc5_wire_payload(codes[1]))
    demod, carrier = await send_frames(dut, pushes, total=125 * MS)
    frames = frames_from_demod(demod)
    assert len(frames) == 2, f"{len(frames)} frames"
    got = [decode_rc5(fr) for fr in frames]
    assert got == codes, f"RC-5 decoded {[hex(c) for c in got]}"
    f, duty = check_carrier(demod, carrier, 36.0)
    dut._log.info(f"PASS RC-5 {[hex(c) for c in got]}, carrier {f:.2f} kHz duty {duty:.2f}")


@cocotb.test()
async def test_ir_sirc_12_and_20(dut):
    """Sony SIRC 12-bit (cmd 0x15, addr 0x01) and 20-bit (cmd 0x33, addr 0x1A, ext 0xC5); the
    20-bit frame (4 bytes) is pushed while the 12-bit one is going out and waits for its gap."""
    cases = [(12, 0x15 | 0x01 << 7), (20, 0x33 | 0x1A << 7 | 0xC5 << 12)]
    frames_in = [[0x80 | n] + list(v.to_bytes((n + 7) // 8, "little")) for n, v in cases]
    pushes = burst(100, frames_in[0]) + burst(20 * MS, frames_in[1])
    demod, carrier = await send_frames(dut, pushes, total=100 * MS)
    frames = frames_from_demod(demod)
    assert len(frames) == 2, f"{len(frames)} frames"
    for fr, (n, v) in zip(frames, cases):
        got = decode_sirc(fr)
        assert got == (n, v), f"SIRC decoded {got}, expected {(n, hex(v))}"
    f, duty = check_carrier(demod, carrier, 40.0)
    dut._log.info(f"PASS SIRC-12 + SIRC-20, carrier {f:.2f} kHz duty {duty:.2f}")


@cocotb.test()
async def test_ir_nec_frame_and_repeat(dut):
    """NEC address 0x04 command 0x16 (with inverses); the 5th byte is pushed 1 ms after the
    first four, and an NEC repeat frame 30 ms later (it waits for the gap)."""
    nec = [0x04, 0xFB, 0x16, 0xE9]
    pushes = burst(100, [0x20] + nec[:3]) + [(1 * MS, nec[3]), (30 * MS, 0x00)]
    demod, carrier = await send_frames(dut, pushes, total=125 * MS)
    frames = frames_from_demod(demod)
    assert len(frames) == 2, f"{len(frames)} frames"
    n, val = decode_pulse_distance(frames[0], 9000, 4500)
    assert (n, val) == (32, int.from_bytes(bytes(nec), "little")), f"NEC decoded {n} bits 0x{val:08x}"
    assert decode_nec_repeat(frames[1]), f"NEC repeat frame {frames[1]}"
    f, duty = check_carrier(demod, carrier, 38.0)
    dut._log.info(f"PASS NEC 0x{val:08x} + repeat, carrier {f:.2f} kHz duty {duty:.2f}")


@cocotb.test()
async def test_ir_samsung32(dut):
    """Samsung32 custom 0x07 0x07, data 0x02 0xFD."""
    data = [0x07, 0x07, 0x02, 0xFD]
    pushes = burst(100, [0x60] + data[:3]) + [(1 * MS, data[3])]
    demod, carrier = await send_frames(dut, pushes, total=66 * MS)
    frames = frames_from_demod(demod)
    assert len(frames) == 1, f"{len(frames)} frames"
    n, val = decode_pulse_distance(frames[0], 4500, 4500)
    assert (n, val) == (32, int.from_bytes(bytes(data), "little")), f"Samsung32 decoded {n} bits 0x{val:08x}"
    check_carrier(demod, carrier, 38.0)
    dut._log.info(f"PASS Samsung32 0x{val:08x}")
