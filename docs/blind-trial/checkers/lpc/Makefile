# Blind trial, LPC checker.
#
#   make selftest          peripheral model and test flow vs the pure-Python reference host
#                          (no simulator; the second part needs cocotb importable)
#   make test              RTL on Verilator, Lean lockstep on if .lake/build/bin/plumb-golden exists
#   make test-gl           Tiny Tapeout routed netlist (test/gate_level_netlist.v, needs PDK_ROOT)
#   make test-gate         Yosys gate netlist (build/yosys/tt_um_plumb_gates.v, as `make gate-sim`)
#
# Needs firmware/programs/blind_lpc.pasm and blind_lpc_clk.pasm (the implementer's, copied in).
# Run inside the dev shell: nix develop -c make -C docs/blind-trial/checkers/lpc test
# LPC_SEED and LPC_RANDOM set the random seed and the number of random cycles.

ROOT := $(abspath $(CURDIR)/../../../..)
HERE := $(CURDIR)
SIM ?= verilator
TESTENV = PYTHONPATH=$(HERE):$(ROOT)/test:$(ROOT)/firmware:$$PYTHONPATH

.PHONY: selftest test test-gl test-gate

selftest:
	python3 $(HERE)/selftest_lpc_model.py
	python3 $(HERE)/selftest_bench.py

test:
	$(TESTENV) $(MAKE) -C $(ROOT)/test SIM=$(SIM) COCOTB_TEST_MODULES=test_blind_lpc_checker \
		SIM_BUILD=sim_build/blind_lpc_$(SIM)

test-gl:
	$(TESTENV) $(MAKE) -C $(ROOT)/test SIM=$(SIM) GATES=yes COCOTB_TEST_MODULES=test_blind_lpc_checker \
		SIM_BUILD=sim_build/blind_lpc_gl

test-gate:
	$(TESTENV) $(MAKE) -C $(ROOT)/test -f Makefile.gate COCOTB_TEST_MODULES=test_blind_lpc_checker \
		SIM_BUILD=sim_build_gate_blind_lpc
