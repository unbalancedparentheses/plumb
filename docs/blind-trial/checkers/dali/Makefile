# cocotb runner for the DALI blind-trial checker (test_blind_dali_checker.py).
#   make                 Verilator RTL + Lean lockstep (the default here)
#   make GATES=yes       routed netlist (test/gate_level_netlist.v), Icarus
#   make selftest        gear model vs the pure-Python reference control device
# Needs firmware/programs/blind_dali.pasm (or DALI_PASM=...) and .lake/build/bin/plumb-golden.

SIM ?= verilator
TOPLEVEL_LANG ?= verilog
REPO := $(abspath $(CURDIR)/../../../..)
SRC_DIR = $(REPO)/src
PROJECT_SOURCES = PlumbPinXbar.sv PlumbEventXbar.sv PlumbCodecStep.sv PlumbRxFifo.sv \
	PlumbEthTxStep.sv PlumbLaneStep.sv PlumbCore.sv tt_um_plumb.sv

ifneq ($(GATES),yes)
  SIM_BUILD = sim_build/rtl_$(SIM)
  VERILOG_SOURCES += $(addprefix $(SRC_DIR)/,$(PROJECT_SOURCES))
else
  SIM = icarus
  SIM_BUILD = sim_build/gl
  COMPILE_ARGS += -DGL_TEST -DFUNCTIONAL -DSIM
  PDK ?= ihp-sg13cmos5l
  PDK_CELL_PREFIX = $(patsubst ihp-%,%,$(PDK))
  PDK_LIBS_REF = $(PDK_ROOT)/$(PDK)/libs.ref
  VERILOG_SOURCES += $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_io/verilog/$(PDK_CELL_PREFIX)_io.v
  VERILOG_SOURCES += $(wildcard $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_stdcell/verilog/$(PDK_CELL_PREFIX)_udp.v)
  VERILOG_SOURCES += $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_stdcell/verilog/$(PDK_CELL_PREFIX)_stdcell.v
  VERILOG_SOURCES += $(REPO)/test/gate_level_netlist.v
endif

COMPILE_ARGS += -I$(SRC_DIR)

ifeq ($(SIM),icarus)
  COMPILE_ARGS += -g2012
  VERILOG_SOURCES += $(REPO)/test/tb.v
  TOPLEVEL = tb
else
  TOPLEVEL = tt_um_plumb
endif

COCOTB_TEST_MODULES = test_blind_dali_checker

include $(shell cocotb-config --makefiles)/Makefile.sim

.PHONY: selftest
selftest:
	python3 -m pytest -q test_dali_gear_selftest.py
