.PHONY: all lean smoke test gate-sim yosys-sat formal fpga-ulx3s check-sorry clean

all: lean smoke check-sorry test yosys-sat gate-sim formal

lean:
	lake build Plumb plumb-golden plumb-smoke

smoke:
	lake exe plumb-smoke

check-sorry:
	@mkdir -p build
	@echo "Running Lean 4 kernel axiom audit on all 16 headline Plumb theorems..."
	@lake build Plumb.Proofs.AxiomAudit 2>&1 | tee build/axiom_audit.txt | grep -E "depends on axioms:"
	@if grep -qE 'sorryAx|axiom ' build/axiom_audit.txt; then \
		echo "ERROR: Unproven sorryAx detected in axiom audit!"; exit 1; \
	else \
		echo "PASS: Zero sorryAx — all 16 headline Plumb theorems are machine-checked!"; \
	fi

test:
	$(MAKE) -C test

yosys-sat:
	./test/run_yosys_checks.sh

gate-sim: yosys-sat
	$(MAKE) -C test -f Makefile.gate

formal:
	cd test && sby -f plumb_formal.sby

fpga-ulx3s:
	./fpga/ulx3s/build_ulx3s.sh

clean:
	rm -rf test/sim_build test/sim_build_gate test/results.xml test/plumb_formal build/
