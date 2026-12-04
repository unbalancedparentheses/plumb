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

# A fast subset of the protocol census (`make census` runs all of it; docs/CENSUS.md).
from census_dmx512 import test_census_dmx512  # noqa: F401, E402
from census_mdio import test_census_mdio  # noqa: F401, E402
from census_jtag import test_census_jtag  # noqa: F401, E402
from census_st7735 import test_census_st7735  # noqa: F401, E402
from census_avr_pdi import test_census_avr_pdi  # noqa: F401, E402
from census_miller import test_census_miller  # noqa: F401, E402
from census_spdif import test_census_spdif  # noqa: F401, E402
