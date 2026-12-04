# Plumb cocotb Makefile (Tiny Tapeout IHP CMOS5L compatible)
# Supports:
#   - `make`              (Verilator fast simulation + Lean 4 lockstep)
#   - `make SIM=icarus`   (Icarus Verilog -g2012 + tb.fst waveform dump — Tiny Tapeout CI)
#   - `make GATES=yes`    (Tiny Tapeout IHP sg13cmos5l post-P&R gate-level test)

SIM ?= icarus
FST ?= -fst
TOPLEVEL_LANG ?= verilog

SRC_DIR = $(CURDIR)/../src
PROJECT_SOURCES = \
	PlumbPinXbar.sv \
	PlumbEventXbar.sv \
	PlumbCodecStep.sv \
	PlumbRxFifo.sv \
	PlumbLaneStep.sv \
	$(notdir $(wildcard $(SRC_DIR)/PlumbEthTxStep.sv)) \
	PlumbCore.sv \
	tt_um_plumb.sv

ifneq ($(GATES),yes)
  SIM_BUILD = sim_build/rtl_$(SIM)
  VERILOG_SOURCES += $(addprefix $(SRC_DIR)/,$(PROJECT_SOURCES))
else
  SIM_BUILD = sim_build/gl
  COMPILE_ARGS += -DGL_TEST -DFUNCTIONAL -DSIM
  PDK ?= ihp-sg13cmos5l
  PDK_CELL_PREFIX = $(patsubst ihp-%,%,$(PDK))
  PDK_LIBS_REF = $(PDK_ROOT)/$(PDK)/libs.ref
  VERILOG_SOURCES += $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_io/verilog/$(PDK_CELL_PREFIX)_io.v
  VERILOG_SOURCES += $(wildcard $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_stdcell/verilog/$(PDK_CELL_PREFIX)_udp.v)
  VERILOG_SOURCES += $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_stdcell/verilog/$(PDK_CELL_PREFIX)_stdcell.v
  VERILOG_SOURCES += $(CURDIR)/gate_level_netlist.v
endif

COMPILE_ARGS += -I$(SRC_DIR)

ifeq ($(SIM),icarus)
  COMPILE_ARGS += -g2012
  VERILOG_SOURCES += $(CURDIR)/tb.v
  TOPLEVEL = tb
else
  TOPLEVEL = tt_um_plumb
  ifeq ($(WAVES),1)
    EXTRA_ARGS += --trace-fst
  endif
endif

COCOTB_TEST_MODULES = test

include $(shell cocotb-config --makefiles)/Makefile.sim
