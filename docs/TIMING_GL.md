# Timing of the routed netlist: STA, Fmax and timed gate-level simulation

This report checks the **routed** Plumb netlist, the one in the GDS, against real delays:
static timing analysis (STA) at three PVT corners with the extracted parasitics, and the
cocotb suite run on the netlist with those delays back-annotated (SDF), in cycle lockstep with
the Lean golden model. It complements [`make routed-equiv`](./VERIFICATION.md#5-routed-netlist-equivalence-make-routed-equiv),
which proves the same netlist logically equal to `src/` but says nothing about delays.

```bash
nix develop --command make gl-timed        # STA (3 corners) + 4 tests timed at slow 50 MHz, ~15 min
nix develop --command make gl-timed-full   # STA + all 22 tests at slow 50 MHz, slow 60 MHz, fast 50 MHz
```

Script: [`test/run_timed_gl.sh`](../test/run_timed_gl.sh). Outputs in `build/timed_gl/`
(`sta_<corner>.rpt`, `tt_um_plumb_<corner>.sdf`, `summary_<corner>_<period>ps.txt`, one log per test).

## Summary

| Corner (Liberty) | Setup WNS @ 50 MHz | Hold WNS | Fmax | Setup WNS @ 60 MHz |
| --- | ---: | ---: | ---: | ---: |
| slow (1.08 V, 125 °C) | **+1.913 ns** | +0.634 ns | **55.3 MHz** | **−1.421 ns** (fails) |
| typ (1.20 V, 25 °C) | +6.771 ns | +0.305 ns | 86.6 MHz | +4.771 ns |
| fast (1.32 V, −40 °C) | +8.533 ns | +0.118 ns | 131.5 MHz | +6.533 ns |

- **50 MHz holds at every corner**, with margin, and the setup/hold numbers are exactly the
  ones LibreLane signed off (`docs/layout/metrics.json`), which shows the constraints below
  reproduce the flow's.
- **60 MHz:** Plumb **cannot claim 60 MHz at the slow (worst-case) corner**: the
  register-to-register critical path misses by 1.42 ns, and the worst-case Fmax is 55.3 MHz.
  At the **typical corner (1.2 V, 25 °C) it runs at up to 86.6 MHz**, so 60 MHz holds there with
  4.8 ns to spare (5.1 ns on register-to-register paths). The honest claim is
  "**50 MHz guaranteed across PVT, 55 MHz worst case, ~85 MHz typical**", for the macro alone
  (the Tiny Tapeout IO ring and mux are not modelled; see Caveats).
- **Critical path:** a lane's next-state logic, not the crossbars. Lane 0's program counter
  (a duplicated `pc` flip-flop) → its buffer tree → the 64:1 instruction-memory read mux
  (`imem0[pc]`, `mux4` cells) → decode → ALU → lane-state next-state mux → `lane0_st[51]`
  (`delay[5]`). All 97 endpoints within 1.9 ns of the worst are lane-state registers (lane 0,
  then lanes 2 and 1).
- **About 10.7 ns of the 17.6 ns critical data path is buffer cells**, 6.1 ns of it in weak
  `buf_1` fanout cells with 0.7–1.5 ns slews (the flow only had to close 20 ns). An estimate that upsizes them
  alone, on the routed parasitics, gives **~74 MHz at the slow corner with no RTL change**;
  see "Closing 60 MHz".
- **Timed gate-level simulation: 66 / 66 test runs pass, 0 setup/hold violations.** All 22
  cocotb tests on the SDF-annotated routed netlist, in cycle lockstep with the Lean model, at
  slow 50 MHz (max delays), slow 60 MHz and fast 50 MHz (min delays): 383,915 clock cycles per
  run, 4,808 flip-flops checked on every edge. Worst observed setup slack 3.03 ns (slow, 50 MHz),
  worst observed hold slack 0.44 ns (fast). The 60 MHz slow-corner pass does **not** contradict
  STA: the tests do not exercise the failing path with its worst transition (details below).

## Method

### Inputs (all pinned and checksummed by the script)

| Input | Source | sha256 |
| --- | --- | --- |
| Routed netlist `tt_um_plumb.v.gz` | release [`layout-cb02e83`](https://github.com/unbalancedparentheses/plumb/releases/tag/layout-cb02e83) (Tiny Tapeout CI, commit `cb02e83`) | `c3b220a7…` |
| Parasitics `tt_um_plumb.nom.spef.gz` | same release (OpenROAD extraction, nominal RC) | `242a4090…` |
| Liberty `sg13cmos5l_stdcell_{slow_1p08V_125C,typ_1p20V_25C,fast_1p32V_m40C}.lib` | IHP-Open-PDK `89d42ee` (the commit the flow used, `docs/layout/pdk.json`) | in script |
| Cell models `sg13cmos5l_stdcell.v`, `sg13cmos5l_udp.v` (with `specify` blocks) | IHP-Open-PDK `89d42ee` | in script |

`src/` has not changed since `cb02e83`; `make routed-equiv` proves this netlist equal to it.

### Tools

| Tool | Version | From |
| --- | --- | --- |
| OpenSTA (`sta`) | 3.1.0, in OpenROAD 26Q3 | nixpkgs (flake lock `2786a2a`), now in `flake.nix` |
| Icarus Verilog | 13.0 (stable) | nixpkgs |
| cocotb | 2.1.0 | nixpkgs |
| Lean golden model | `plumb-golden` | `lake build plumb-golden` |

### Static timing (`scripts/sta_routed.tcl`)

OpenSTA reads the routed netlist, the SPEF and one Liberty corner. The constraints mirror
LibreLane's default SDC as Tiny Tapeout runs it: 20 ns clock on `clk`, **propagated** clock
(the real clock tree, post-CTS), 0.25 ns clock uncertainty, 5 % timing derate (late paths ×1.05,
early ×0.95), input and output external delays of 20 % of the period on every data port, inputs
driven by a `buf_4`, 6 fF on each output. With these, the 50 MHz worst setup and hold slacks
equal the flow's own `metrics.json` to the picosecond at all three corners (slow 1.913 / 0.634,
typ 6.771 / 0.305, fast 8.533 / 0.118 ns). The max-slew violation counts match too (21 / 0 / 0);
the max-capacitance counts are within one (10 / 11 / 13 here, 11 / 12 / 13 in `metrics.json`).

Slack is reported per path class (register→register, input→register, register→output,
input→output). Fmax per class solves slack = 0 from the 50 MHz slack (it is affine in the period:
slope 1 for register paths, 0.8 for one IO end, 0.6 for input→output), and the chip Fmax is then
re-timed at that period as a check (residual slack within ±0.004 ns at every corner).

### Timed gate-level simulation

1. **SDF.** OpenSTA writes an SDF 3.0 per corner from the routed netlist + SPEF: `IOPATH` delays
   per cell arc (slew- and load-dependent), `INTERCONNECT` delays per wire (94,785 of them), and
   `TIMINGCHECK` setup/hold for every flip-flop.
2. **Icarus fixes** (`scripts/sdf_for_icarus.py`). Icarus 13 has two limits, both checked on a
   two-cell design: `$sdf_annotate` ignores its min/typ/max argument and always reads the *typical*
   field, which OpenSTA leaves empty (`(min::max)`, read as 0); and it parses `$setuphold` but never
   fires its notifier ("Timing checks are not supported"), and skips SDF `TIMINGCHECK`. So the
   script rewrites every triple to one value: **max (late) delays for slow and typ, min (early)
   delays for fast**, the setup- and hold-critical views. And it turns the SETUP/HOLD entries of all
   4,808 flip-flops into a Verilog **timing monitor** that, at each flop's own pins (after wire
   delay), measures the time from every `D` change to the next active clock edge (setup) and from
   every clock edge to the next `D` change (hold), compares them with that flop's SDF requirement
   (worst of the rising/falling-`D` values), counts violations and reports the worst observed slack.
3. **Netlist for simulation.** The 63,207 fill/decap cells and 249 antenna diodes have no outputs
   and are dropped (112,054 → 48,598 instances; their 249 wire delays to antenna pins go too).
   This only matters for speed: Icarus looks up every SDF instance name linearly, and annotation
   drops from 692 s to 280 s per process (measured on an idle machine).
4. **Simulation.** Icarus `-gspecify -ginterconnect`, testbench [`test/tb_timed.v`](../test/tb_timed.v)
   (`$sdf_annotate` + the monitor), cocotb runs [`test/test_plumb.py`](../test/test_plumb.py)
   unchanged except for two environment knobs: `PLUMB_CLK_PS` (the clock period; RTL runs keep
   10 ns) and `PLUMB_SAMPLE_PS`, the point after each rising edge where the harness samples the
   outputs and drives the next inputs. The RTL runs use 1 ns. With real delays that is too early
   (clock-to-output paths take several ns), so the timed runs use **half a period**: outputs get
   half a period to settle after the edge, new inputs half a period to reach the flops before the
   next. Every cycle is still compared bit for bit with the Lean model. Each test runs in its own
   simulator process (the tests are independent, each starts from its own reset), all runs share
   one process pool.
5. **Pass criteria** (50 MHz runs): every test passes, Icarus reports no SDF error, and the monitor
   reports 0 setup/hold violations. Faster runs are characterisation: reported, not failing.

## Results

### STA per corner and path class (50 MHz, nominal SPEF)

| Corner | Class | Setup slack | Hold slack | Fmax | Setup slack @ 60 MHz |
| --- | --- | ---: | ---: | ---: | ---: |
| slow | reg → reg | 1.913 | 0.634 | **55.3 MHz** | **−1.421** |
| slow | in → reg | 6.585 | 3.804 | 85.0 MHz | 3.918 |
| slow | reg → out | 9.774 | 5.389 | 128.5 MHz | 7.107 |
| slow | in → out | 3.835 | 12.349 | 73.5 MHz | 1.835 |
| typ | reg → reg | 8.456 | 0.305 | **86.6 MHz** | 5.123 |
| typ | in → reg | 10.065 | 3.736 | 134.8 MHz | 7.399 |
| typ | reg → out | 11.960 | 4.843 | 198.0 MHz | 9.293 |
| typ | in → out | 6.771 | 10.586 | 114.7 MHz | 4.771 |
| fast | reg → reg | 12.394 | 0.118 | **131.5 MHz** | 9.060 |
| fast | in → reg | 12.118 | 3.691 | 206.1 MHz | 9.452 |
| fast | reg → out | 13.212 | 4.517 | 286.9 MHz | 10.545 |
| fast | in → out | 8.533 | 9.623 | 173.1 MHz | 6.533 |

All values in ns. The in → out paths are the `cfg_mode` (`ui_in[7]`) readback mux onto `uo_out`;
they carry 40 % of the period as external delay, which is why they are the worst 50 MHz path at
typ and fast while register → register paths set Fmax at every corner. (`docs/info.md` quotes
75.6 MHz typical, which is 1/(20 − 6.771) ns: that formula treats the IO path as if its external
delays did not scale with the period.)

Electrical checks at the slow corner: 21 pins over the 2.51 ns max-slew
limit (worst 3.31 ns, on an `a221oi_1` output driving a long wire) and 10 small
max-capacitance overshoots (worst 0.37 pF against a 0.30 pF limit, on buffer outputs). They lengthen the paths they are on
(and are in the delays above) but none of them is on a failing path at 50 MHz.

### Critical path (slow corner, 50 MHz, derated)

| Segment | Cells | Time |
| --- | --- | ---: |
| Clock tree to launch flop | 5 buffers | 1.00 ns |
| Lane-0 PC bit, `_70414_` (a flow-made duplicate of a `pc` flop) clock→Q | `dfrbpq_1` | 0.87 ns |
| PC fanout tree to the read-mux selects | 4× `buf_8` + 4× `buf_1` "fanout" cells (1.0–1.5 ns slews) | 5.68 ns |
| 64:1 `imem0` read mux, 16 bits (`mux4` + `a21oi`/`a221oi` tree) | 4 cells | 3.19 ns |
| Decoded-field fanout | 3× `buf_8`, 3× `buf_1`, `buf_2` | 3.92 ns |
| ALU / next-state select (`xnor2`, `mux2`, `or2`, `a221oi`, `nor2`, `nand2`, `a21oi`, and 5 buffers) | 13 cells | 2.69 ns |
| Hold-fix delay cells left on the path | 2× `dlygate4sd3_1` | 1.27 ns |
| Capture: `_70431_` = `u_core.lane0_st[51]` (`delay[5]`) | setup 0.19, uncertainty 0.25, CRPR | |
| **Arrival / required** | | **18.615 / 20.527 → +1.913 ns** |

The 97 endpoints with slack under 3.83 ns are all lane-state registers: 57 of lane 0
(`lane0_st`: the six flow-duplicated `pc` flops, `r0`–`r3`, `delay`, `evtOut`), 24 of lane 2,
12 of lane 1 and 4 more duplicated `pc` flops. Crossbars, codecs, FIFOs and the host interface
are not near critical.

### Closing 60 MHz at the slow corner

The critical path is short on logic and long on wire and weak buffers: about 10.7 ns of buffer
cells, 6.1 ns of it in `buf_1` "fanout" cells each driving 8 loads, plus 1.3 ns of hold-delay cells.
LibreLane only upsizes until the constraint is met, and the constraint was 20 ns.

[`scripts/sta_whatif_resize.tcl`](../scripts/sta_whatif_resize.tcl) estimates the gain on the
routed netlist and parasitics (only drive strengths change, no re-placement):

| What-if (slow corner, 60 MHz constraints) | Setup WNS | Hold WNS | Fmax (reg → reg) |
| --- | ---: | ---: | ---: |
| As routed | −1.421 ns | +0.634 ns | 55.3 MHz |
| 2,853 `fanout*`/`wire*` `buf_1` → `buf_4` | **+3.195 ns** | +0.534 ns | **≈ 74 MHz** |
| … and 651 `_1` cells → `_2` on the 200 worst paths | +3.672 ns | +0.534 ns | ≈ 77 MHz |

So the obvious fix is **physical, not architectural: re-harden with a tighter clock target**
(e.g. `CLOCK_PERIOD` 15 ns in `src/config.json`, a flow setting, not RTL), so the resizer upsizes
the fanout trees and stops putting hold buffers on setup-critical paths. Expected: ~70+ MHz at the
slow corner (the in → out `cfg_mode` path, 73.5 MHz, becomes next), at some area and power cost.
This is an estimate; a re-harden changes placement and routing, and has not been run.

An RTL change would be the second step, not the first. The 64:1 read mux sits between the PC and
the instruction, so the classic fix, registering the fetched instruction, adds a pipeline stage
and changes Plumb's cycle-exact timing, which the ISA and the proofs depend on. A
cycle-preserving option is to fetch from the *next* PC at the end of the previous cycle
(`ir <= imem[pc_next]`); that moves the mux off this path but onto the `pc_next` path, so it only
pays off if `pc_next` is computed early, and it would need the Lean model and proofs to follow.
Not done here (`src/` unchanged).

### Timed gate-level simulation

`make gl-timed-full`, last run 2026-12-04, log: [`docs/layout/timed_gl.log`](./layout/timed_gl.log).
Each cell: result · worst observed slack (ns) from the timing monitor, setup for the slow runs,
hold for the fast run. "Cycles" is per run (the 60 MHz run has the same cycle count, shorter time).
Every run: 0 setup/hold violations, 0 SDF errors, 0 lockstep divergences.

| Test | Cycles | slow 50 MHz (setup) | slow 60 MHz (setup) | fast 50 MHz (hold) |
| --- | ---: | :-: | :-: | :-: |
| `test_11_onewire_single_pin_master` | 108,030 | PASS · 4.2947 | PASS · 1.8040 | PASS · 0.4404 |
| `test_15_ethernet_10baset_udp_pcap` | 44,565 | PASS · 3.8130 | PASS · 1.4100 | PASS · 0.4404 |
| `test_10_ws2812b_neopixel` | 36,780 | PASS · 4.1518 | PASS · 2.4848 | PASS · 0.4404 |
| `test_16_live_streaming_10baset_ethernet` | 36,290 | PASS · 4.0479 | PASS · 1.3460 | PASS · 0.4404 |
| `test_17_can20_open_drain_frame` | 22,680 | PASS · 4.2947 | PASS · 2.6277 | PASS · 0.4404 |
| `test_output_crossbar_all_routes` | 19,925 | PASS · 3.6805 | PASS · 1.6590 | PASS · 0.4404 |
| `test_08_usb_ls_bidirectional_hid_enumeration` | 17,375 | PASS · 3.7273 | PASS · 2.0603 | PASS · 0.4404 |
| `test_13_usb_ls_8byte_hid_keyboard_report` | 15,245 | PASS · 3.7273 | PASS · 2.0603 | PASS · 0.4404 |
| `test_01_uart_tx_and_crossbar` | 1,375 | PASS · 3.6408 | PASS · 1.9738 | PASS · 0.4404 |
| `test_02_uart_rx` | 895 | PASS · 3.9805 | PASS · 2.3135 | PASS · 0.4404 |
| `test_02b_uart_rx_back_to_back_fractional_baud` | 3,020 | PASS · 3.9805 | PASS · 2.3135 | PASS · 0.4404 |
| `test_03_spi_master_full_duplex` | 1,290 | PASS · 3.4325 | PASS · 1.7655 | PASS · 0.4404 |
| `test_04_i2c_open_drain_master` | 14,230 | PASS · 4.0054 | PASS · 2.3384 | PASS · 0.4404 |
| `test_04b_i2c_fast_mode_400khz` | 5,700 | PASS · 4.2947 | PASS · 2.6277 | PASS · 0.4404 |
| `test_05_usb_ls_codec_and_bitstuff` | 3,385 | PASS · 3.7273 | PASS · 1.9285 | PASS · 0.4404 |
| `test_06_concurrent_multilane_and_mitm_fault_inject` | 2,620 | PASS · 3.3728 | PASS · 1.7058 | PASS · 0.4404 |
| `test_07_constrained_random_4lane_lockstep` | 9,795 | PASS · 3.0304 | PASS · 1.3634 | PASS · 0.4404 |
| `test_09_concrete_compiled_firmware` | 5,740 | PASS · 3.0370 | PASS · 1.3700 | PASS · 0.4404 |
| `test_12_manchester_codec_loopback` | 3,095 | PASS · 3.6408 | PASS · 1.9738 | PASS · 0.4404 |
| `test_14_4lane_simultaneous_kitchen_sink` | 12,270 | PASS · 3.6408 | PASS · 1.9738 | PASS · 0.4404 |
| `test_18_ethernet_rx_to_uart_bridge` | 6,265 | PASS · 3.3728 | PASS · 1.7058 | PASS · 0.4404 |
| `test_19_swd_host_reads_rp2040_dpidr` | 13,345 | PASS · 3.8482 | PASS · 2.1812 | PASS · 0.4404 |
| **Total** | **383,915** | **22 / 22** · 3.030 | **22 / 22** · 1.346 | **22 / 22** · 0.440 |

Worst observed slow-corner hold slack is 1.17 ns in every test (same flop, `_70975_`).

**Run time.** Icarus spends 280 s (idle machine) annotating the SDF before time 0, then about
25 ms per clock cycle at the slow corner (`test_output_crossbar_all_routes`: 19,925 cycles in
805 s, idle). The full run is 66 independent simulator processes, 1,924 CPU-minutes; it took
2 h 8 min wall with 32 processes in parallel on a shared, heavily loaded 32-core machine
(1-Wire, 108,030 cycles, is the longest test: 2 h 7 min under that load). `make gl-timed`
(4 short tests at slow 50 MHz, 6,655 cycles, all PASS with 0 violations) took 941 s of simulation
with `JOBS=2`, plus about a minute of STA.

**Reading the 60 MHz result.** All 22 tests pass at 60 MHz on the slow corner with no violation,
while STA says the corner fails 60 MHz by 1.421 ns. Both are right:
- Without STA's margins (no 5 % derate, no 0.25 ns uncertainty, the same delays the SDF carries),
  the worst register-to-register path at 60 MHz is still short by 0.27 ns. The simulation would
  fail only if a test drove that exact path (lane 0's PC through the `imem0` read mux into
  `delay[5]`) with its slowest transition, which none does.
- The worst slack the monitor observed at 50 MHz, 3.03 ns, shrinks by 1.67 ns at 60 MHz (to
  1.36 ns), not by the 3.33 ns period change: it is on a path from an input, which the harness
  drives half a period after the edge. Register-to-register paths in these tests had more margin.

So the simulation shows the tests do not hit the slow corner's critical path; it is not evidence
that the chip meets 60 MHz there. STA is the sign-off.

## Caveats

- **Macro only.** The Tiny Tapeout harness is not modelled: the IO pads, the mux that routes
  `ui_in`/`uo_out`/`uio_*` to the selected project, and its clock path. They add several ns to every
  IO path and are outside this netlist and SPEF. The 20 % IO budgets in STA and the half-period
  sampling in simulation are assumptions, not measurements of the TT chip; the register-to-register
  Fmax does not depend on them.
- **One RC corner.** The release has only the nominal SPEF (`nom`); min/max RC extraction was not
  available, so every corner uses nominal wires with slow/typ/fast cells.
- **Single-value delays in simulation.** Each run uses one delay per arc (max for slow and typ, min
  for fast). Derate and clock uncertainty are STA margins and are not in the SDF, so the simulation
  is less pessimistic than STA: a 60 MHz slow-corner run can pass while STA says −1.42 ns.
- **Timing checks by monitor.** Setup/hold are checked by the generated monitor, not by the cell
  models' `$setuphold` (Icarus ignores it). `$width` and `$recrem` are not checked: the clock is
  ideal at the macro pin, and every flip-flop's `RESET_B` is tied high (the reset is synchronous),
  so recovery/removal cannot occur. Conditional `IOPATH`s (`COND`, on `mux4` selects) produce no
  SDF error; Icarus's handling of them was not separately checked.
- **Coverage.** Simulation exercises the paths the tests exercise; STA covers every path. The STA
  numbers are the sign-off; the simulation shows the netlist with real delays still matches the Lean
  model cycle for cycle under the test stimulus.
- **No power pins.** The netlist has none, so this is not the power-aware `GL_TEST` run.
