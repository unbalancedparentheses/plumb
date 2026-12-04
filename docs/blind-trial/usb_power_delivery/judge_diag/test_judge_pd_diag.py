"""Blind trial, usb_power_delivery: the judge's diagnostic (not a pass criterion).

Locates the failure of the checker's test_pd_goodcrc_reception. It reuses the checker's start-up,
host driver, reply model and checks unchanged; only the sequence of frames differs.

  PYTHONPATH=$PWD/docs/blind-trial/checkers/usb_power_delivery:$PWD/docs/blind-trial/usb_power_delivery/judge_diag \
    nix develop -c make -C test SIM=verilator COCOTB_TEST_MODULES=test_judge_pd_diag
"""
import cocotb
import pd_host as H
from test_blind_usb_pd_checker import finish, start


@cocotb.test()
async def diag_rx_suite_without_leading_unrequested_frame(dut):
    """The checker's 12 reply cases, without the frame that requests no reception before them."""
    h, host = await start(dut, rx=True)
    try:
        errs = await H.run_rx_suite(host, dut._log.info)
        finish(dut, "diag_rx_suite_without_leading_unrequested_frame", errs, h)
    finally:
        h.close()


@cocotb.test()
async def diag_three_unrequested_frames(dut):
    """Lanes 0-3 enabled as INTERFACE.md's reception setup says, but no frame requests
    reception (INTERFACE.md: such a host sees exactly the transmitter)."""
    h, host = await start(dut, rx=True)
    try:
        errs = []
        for i, msg in enumerate((H.source_caps(3, 0), H.source_caps(1, 1), H.control(3, 2))):
            r = await host.send_frame(msg)
            errs += H.check_frame(f"unrequested frame {i}", r, host.n_frames, dut._log.info)
        finish(dut, "diag_three_unrequested_frames", errs, h)
    finally:
        h.close()
