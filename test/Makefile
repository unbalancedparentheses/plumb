SIM ?= verilator
TOPLEVEL_LANG ?= verilog

VERILOG_SOURCES += $(CURDIR)/../rtl/gen/plumb_lane.sv
VERILOG_SOURCES += $(CURDIR)/../rtl/gen/plumb_codec.sv
VERILOG_SOURCES += $(CURDIR)/../rtl/gen/plumb_codec_step.sv
VERILOG_SOURCES += $(CURDIR)/../rtl/gen/plumb_pin_xbar.sv
VERILOG_SOURCES += $(CURDIR)/../rtl/gen/plumb_event_xbar.sv
VERILOG_SOURCES += $(CURDIR)/../rtl/tt_um_plumb.sv

TOPLEVEL = tt_um_plumb
COCOTB_TEST_MODULES = test_plumb

ifeq ($(SIM),verilator)
    EXTRA_ARGS += -Wno-DECLFILENAME -Wno-PROCASSINIT -Wno-UNUSEDSIGNAL
endif

include $(shell cocotb-config --makefiles)/Makefile.sim
