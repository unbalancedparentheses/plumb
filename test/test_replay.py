"""
Replays a counterexample found by `scripts/mutants.py classify` (a JSON trace named by
PLUMB_REPLAY) from a real reset, in lockstep with the Lean golden model.

The trace starts in the state the SPI loader reaches after reset: IMEM, lane enables,
crossbars, readback lane, stream flag, serializer configuration and host RX FIFO
contents. This test loads that
configuration over the SPI port, then applies the recorded (ui_in, uio_in) sequence and
reads every lane's HOST_TX back at the end. On src/ it must pass; on the mutant the
lockstep must diverge.

  make -C test SIM=verilator COCOTB_TEST_MODULES=test_replay PLUMB_REPLAY=/path/trace.json
"""

from __future__ import annotations

import json
import os
from pathlib import Path

import cocotb
from cocotb.clock import Clock

from test_plumb import (
    LockstepHarness,
    make_host_rx_cmd,
    make_imem_cmd,
    make_in_xbar_cmd,
    make_lane_en_cmd,
    make_out_xbar_cmd,
    make_readback_lane_cmd,
    make_stream_en_cmd,
    make_verify_override_cmd,
)


@cocotb.test(skip="PLUMB_REPLAY" not in os.environ)
async def test_replay(dut):
    tr = json.loads(Path(os.environ["PLUMB_REPLAY"]).read_text())
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        for lane in range(4):
            if tr["lane_en"] >> lane & 1:
                for addr, word in enumerate(tr["imem"][lane]):
                    if word:  # IMEM is zero after reset
                        await h.send_cmd(make_imem_cmd(lane, addr, word))
        for p in range(16):
            out_src, in_src = (tr["out_sel"] >> (4 * p)) & 15, (tr["in_sel"] >> (4 * p)) & 15
            if out_src != p:
                await h.send_cmd(make_out_xbar_cmd(p, out_src))
            if in_src != p:
                await h.send_cmd(make_in_xbar_cmd(p, in_src))
        for lane, data in enumerate(tr["fifo"]):
            for byte in data:
                await h.send_cmd(make_host_rx_cmd(lane, byte))
        if tr.get("eth"):
            await h.send_cmd((0x9 << 28) | tr["eth"])  # serializer configuration
        await h.send_cmd(make_readback_lane_cmd(tr["rb_lane"]))
        await h.send_cmd(make_verify_override_cmd())  # the trace's programs are not checked
        await h.send_cmd(make_lane_en_cmd(tr["lane_en"]))
        await h.send_cmd(make_stream_en_cmd(bool(tr["stream_en"])))
        await h.step(1, 0x80, 0x00)  # SCLK low: the SPI edge detector is back in its reset state
        for ui, uio in tr["steps"]:
            await h.step(1, ui, uio)
        last_ui, last_uio = tr["steps"][-1] if tr["steps"] else (0, 0)
        await h.step(1, last_ui, last_uio)
        for lane in range(4):
            await h.read_host_tx(lane)
    finally:
        h.close()
