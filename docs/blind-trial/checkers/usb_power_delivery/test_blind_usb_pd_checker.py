"""Blind trial, USB Power Delivery: the checker's cocotb test.

Plumb is the PD source; this test is the sink at the far end of CC. It loads the implementer's
programs named in INTERFACE.md at run time (they are not on the checker's branch), drives the
host interface exactly as INTERFACE.md describes (cfg-mode pushes of N and bytes 0..2, live
streaming of bytes 3.. inside the documented window), and judges CC with the independent sink
model `pd_sink.py` (USB PD chapter 5 rules, every violation reported with its cycle). For
GoodCRC reception it answers with a spec-correct, corrupted, malformed or missing GoodCRC and
checks the status the program reports in lane 0.

The RTL runs in cycle lockstep with the Lean model (`plumb-golden`); the test refuses to run
without it. See README.md for the run command.
"""

from __future__ import annotations

import sys
from pathlib import Path

import cocotb
from cocotb.clock import Clock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "test"))
sys.path.insert(0, str(ROOT / "firmware"))

import plumb_asm  # noqa: E402
import pd_host as H  # noqa: E402
from test_plumb import GOLDEN_BIN, PROG_DIR, LockstepHarness  # noqa: E402


def load_programs(rx: bool) -> dict:
    lanes = (1, 2, 3, 0) if rx else (1, 2, 3)
    missing = [H.PROGRAMS[l] for l in lanes if not (PROG_DIR / H.PROGRAMS[l]).exists()]
    if missing:
        raise AssertionError(
            "implementer's programs not found in firmware/programs/: " + ", ".join(missing)
            + ". Copy them in first (see docs/blind-trial/checkers/usb_power_delivery/README.md).")
    progs = {}
    for l in lanes:
        words = plumb_asm.assemble((PROG_DIR / H.PROGRAMS[l]).read_text())
        assert 0 < len(words) <= 64, f"{H.PROGRAMS[l]}: {len(words)} words"
        progs[l] = words
    return progs


async def start(dut, rx: bool):
    progs = load_programs(rx)
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())
    h = LockstepHarness(dut)
    assert h.proc is not None, (
        f"Lean lockstep is required for this test but {GOLDEN_BIN} is missing: run `lake build plumb-golden`")
    await h.reset()
    host = H.PdHost(h.step, dut._log.info)
    await host.setup(progs, rx=rx)
    return h, host


def finish(dut, name: str, errs, h) -> None:
    if errs:
        for e in errs:
            dut._log.error(e)
        raise AssertionError(f"{name}: {len(errs)} check(s) failed; first:\n{errs[0]}")
    dut._log.info(f"PASS {name}: {h.cycle} cycles, RTL and Lean in lockstep on every cycle")


@cocotb.test()
async def test_pd_source_messages(dut):
    """Source_Capabilities with 1..7 PDOs and control messages, lanes 1-3 (mask 0b1110).

    Every frame: preamble, SOP, 4b5b, header/data layout, CRC-32, EOP, trailing edge, hold and
    release checked against the spec; the decoded message must equal the bytes the host pushed;
    INTERFACE.md's own timing (t0, 83-cycle grid, release offsets) and the lane 2 frame count
    are checked too."""
    h, host = await start(dut, rx=False)
    try:
        errs = await H.run_tx_suite(host, dut._log.info)
        finish(dut, "test_pd_source_messages", errs, h)
    finally:
        h.close()


@cocotb.test()
async def test_pd_goodcrc_reception(dut):
    """All four lanes (mask 0b1111), input crossbar 4..7 <- uio_in[0].

    First a frame without a reception request (transmitter must be unchanged), then one frame
    per reply case: good GoodCRC at 300, ~330, 270 kbit/s and a fractional bit time; corrupted
    CRC; invalid 5b code; cut off before EOP; a reply with a data object; wrong MessageID; Port
    Power Role 1; no reply; an Accept in place of GoodCRC (the chip does not check the type, by
    INTERFACE.md). Lane 0's status is checked against INTERFACE.md, and the host's MessageID /
    role comparison against the spec's GoodCRC rule."""
    h, host = await start(dut, rx=True)
    try:
        msg = H.source_caps(3, 0)
        r = await host.send_frame(msg)
        errs = H.check_frame("no reception requested, lanes 0-3 enabled", r, host.n_frames, dut._log.info)
        errs += await H.run_rx_suite(host, dut._log.info)
        finish(dut, "test_pd_goodcrc_reception", errs, h)
    finally:
        h.close()
