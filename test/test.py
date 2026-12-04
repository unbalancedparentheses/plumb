"""
Tiny Tapeout cocotb entrypoint (`test/test.py`).
Re-exports all Plumb protocol, crossbar, codec, MitM, and Lean 4 lockstep tests from `test_plumb.py`.
Works identically under:
  - Verilator (`TOPLEVEL=tt_um_plumb`)
  - Icarus Verilog (`TOPLEVEL=tb` instantiating `user_project`)
  - Tiny Tapeout IHP `sg13cmos5l` post-P&R `GATES=yes` netlist
"""

from test_plumb import *  # noqa: F401, F403
from test_jitter import *  # noqa: F401, F403  (fast subset; `make jitter-sweep` runs the full grid)
