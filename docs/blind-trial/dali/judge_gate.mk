# Judge's harness: the checker's unmodified cocotb test (../checkers/dali/test_blind_dali_checker.py)
# on the Yosys gate netlist of the current src/, simulated by Verilator, as test/Makefile.gate
# does for the main test suite (random power-up flop state). Lean lockstep stays on.
#
#   (from the repository root, after test/run_yosys_checks.sh step [1/6] has written
#    build/yosys/tt_um_plumb_gates.v)
#   make -C docs/blind-trial/checkers/dali -f ../../dali/judge_gate.mk

SIM ?= verilator
TOPLEVEL_LANG ?= verilog
REPO := $(abspath $(CURDIR)/../../../..)

YOSYS_DATDIR := $(shell yosys-config --datdir)
VERILOG_SOURCES += $(YOSYS_DATDIR)/simcells.v
VERILOG_SOURCES += $(REPO)/build/yosys/tt_um_plumb_gates.v

TOPLEVEL = tt_um_plumb
COCOTB_TEST_MODULES = test_blind_dali_checker
SIM_BUILD = sim_build/gate_yosys_verilator

EXTRA_ARGS += --x-initial unique --x-assign unique -Wno-DECLFILENAME -Wno-UNUSEDSIGNAL \
	-Wno-UNOPTFLAT -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-TIMESCALEMOD

include $(shell cocotb-config --makefiles)/Makefile.sim
