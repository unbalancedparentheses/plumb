.PHONY: census jitter-sweep jitter-report sigrok-check mutants all lean emit sync-src smoke verify-asm timing-check timing-kernel check-sorry test test-icarus fuzz-100k waveforms gate-sim yosys-sat routed-equiv routed-equiv-mutants gl-timed gl-timed-full formal synth-ihp verify-playground submission-check fpga-ulx3s fpga-tn20k clean

all: lean emit sync-src smoke verify-asm timing-check timing-kernel check-sorry test test-icarus fuzz-100k yosys-sat gate-sim formal

lean:
	lake build Plumb plumb-emit plumb-golden plumb-smoke plumb-firmware plumb-timing

emit: lean
	lake exe plumb-emit

sync-src: emit
	python3 scripts/sync_tt_src.py
	verilator --lint-only -Wall --top-module tt_um_plumb src/*.sv

smoke:
	lake exe plumb-smoke

verify-asm:
	lake build plumb-firmware plumb-timing
	python3 scripts/verify_asm_match.py

# Verified timing checker (lean/Plumb/Timing/) on the contracts in firmware/timing/contracts.json.
# A violated contract is an error; known bugs are listed there as expected failures.
timing-check:
	lake build plumb-timing
	python3 scripts/timing_check.py
	python3 scripts/gen_sched_certs.py --check

# Kernel-checked edge-schedule certificates of every shipped program (lean/Plumb/Timing/Certs/,
# `decide +kernel`, no compiled code trusted). Heavy: about 2.3 CPU-hours; at most JOBS modules
# are checked at once (`make timing-kernel JOBS=8`), at nice 15.
JOBS ?= 4
timing-kernel:
	@mkdir -p build
	LEAN_NUM_THREADS=$(JOBS) nice -n 15 python3 scripts/timing_kernel.py --jobs $(JOBS) 2>&1 | tee build/certs_audit.txt | grep -E "depends on axioms|error|building"
	@if grep -qE 'sorryAx|ofReduceBool|error' build/certs_audit.txt; then \
		echo "ERROR: a certificate failed or depends on more than the standard axioms"; exit 1; \
	else \
		echo "PASS: every shipped program's certificate is checked by the kernel."; \
	fi

check-sorry:
	@mkdir -p build
	@echo "Running Lean 4 kernel axiom audit on all headline Plumb theorems..."
	@lake build Plumb.Proofs.AxiomAudit 2>&1 | tee build/axiom_audit.txt | grep -E "depends on axioms:"
	@if grep -qE 'sorryAx|axiom ' build/axiom_audit.txt; then \
		echo "ERROR: Unproven sorryAx detected in axiom audit!"; exit 1; \
	else \
		echo "PASS: no sorryAx in any headline theorem."; \
	fi
	@# Count theorems, not lines: one "'X' depends on axioms: [...]" entry can span several lines.
	@awk '/depends on axioms/ { n++; if (b) c++; b = 0 } /bv_decide\.ax|ofReduceBool|native_decide/ { b = 1 } \
		END { if (b) c++; printf "NOTE: %d of %d headline theorems also trust Lean\047s compiler (bv_decide\047s SAT-certificate checker or native_decide); see docs/WRITEUP.md, Trusted base.\n", c, n }' \
		build/axiom_audit.txt

test:
	$(MAKE) -C test SIM=verilator

# Protocol census (docs/CENSUS.md): one cocotb module per protocol, test/census_<name>.py, each
# in Lean lockstep with an independent far-end model. Slower than `make test`, which runs a subset.
comma := ,
empty :=
space := $(empty) $(empty)
CENSUS_MODULES = $(subst $(space),$(comma),$(sort $(filter-out census_common,$(basename $(notdir $(wildcard test/census_*.py))))))
census:
	$(MAKE) -C test SIM=verilator COCOTB_TEST_MODULES=$(CENSUS_MODULES)

test-icarus:
	$(MAKE) -C test SIM=icarus

# Receive margin under jitter (docs/JITTER.md): the full frequency error x jitter grid for every
# receiver, in Lean lockstep (about an hour; JITTER_RX=uart_rx,usb_rx picks receivers). Not in
# `all`; `make test` runs the fast subset. Results in build/jitter/, plots and tables in docs/jitter/.
JITTER_RX ?=
jitter-sweep:
	lake build plumb-golden
	@mkdir -p build/jitter
	JITTER_GRID=full JITTER_OUT=$(CURDIR)/build/jitter JITTER_RX=$(JITTER_RX) \
		$(MAKE) -C test SIM=verilator COCOTB_TEST_MODULES=test_jitter
	python3 scripts/jitter_report.py build/jitter docs/jitter

jitter-report:
	python3 scripts/jitter_report.py build/jitter docs/jitter

fuzz-100k:
	./test/run_fuzz_100k.sh 100000

# Mutation testing: plant one bug at a time in src/*.sv and run the cocotb suite.
# MUTANTS=N sets the sample size, JOBS the parallelism; results in build/mutants/.
MUTANTS ?= 100
JOBS ?= 8
mutants: lean
	python3 scripts/mutants.py run -n $(MUTANTS) -j $(JOBS)

# Outside check: capture every RTL test's pins and decode them with sigrok's decoders.
sigrok-check:
	PLUMB_CAPTURE_DIR=$(CURDIR)/build/captures $(MAKE) -C test SIM=verilator
	PLUMB_CAPTURE_DIR=$(CURDIR)/build/captures $(MAKE) -C test SIM=verilator COCOTB_TEST_MODULES=$(CENSUS_MODULES)
	python3 scripts/sigrok_check.py build/captures

waveforms:
	python3 scripts/render_waveforms.py

yosys-sat:
	./test/run_yosys_checks.sh

routed-equiv:
	./test/run_routed_equiv.sh

routed-equiv-mutants:
	./test/run_routed_equiv.sh --mutants

# Routed netlist + SPEF: OpenSTA at slow/typ/fast (slack, Fmax, SDF), then the cocotb suite on
# the SDF-annotated netlist in Icarus at the real 50 MHz clock (docs/TIMING_GL.md). Not in `all`:
# gl-timed runs 4 short tests (~15 min); gl-timed-full runs all 22 at slow 50 MHz, slow 60 MHz and
# fast 50 MHz (66 simulator processes, ~32 CPU-hours; JOBS=N in parallel, default 8, ~0.5 GB each).
gl-timed:
	./test/run_timed_gl.sh

gl-timed-full:
	./test/run_timed_gl.sh --full

gate-sim: yosys-sat
	$(MAKE) -C test -f Makefile.gate

formal:
	cd test && sby -f plumb_formal.sby

synth-ihp:
	./scripts/synth_ihp_cmos5l.sh

verify-playground:
	node scripts/verify_playground.mjs

submission-check:
	python3 scripts/submission_check.py

fpga-ulx3s:
	./fpga/ulx3s/build_ulx3s.sh

fpga-tn20k:
	./fpga/tangnano20k/build_tn20k.sh

clean:
	rm -rf test/sim_build test/sim_build_gate test/sim_build_timed test/results.xml test/plumb_formal build/
