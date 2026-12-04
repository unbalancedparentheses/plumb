# What-if estimate for docs/TIMING_GL.md, "Closing 60 MHz at the slow corner": how much
# slow-corner setup slack the routed design gains if the weak buffers the flow left on
# the critical paths were upsized, as a re-harden at a tighter CLOCK_PERIOD would do.
# Parasitics are the routed SPEF, unchanged; only cell drive strengths change, so this is
# an estimate, not a sign-off. Usage (same env as sta_routed.tcl, CORNER=slow):
#   LIB=... NETLIST=... SPEF=... sta -no_splash -exit scripts/sta_whatif_resize.tcl
read_liberty $::env(LIB)
read_verilog $::env(NETLIST)
link_design tt_um_plumb
read_spef $::env(SPEF)
set p 16.6667
create_clock -name clk -period $p [get_ports clk]
set_propagated_clock [all_clocks]
set_clock_uncertainty 0.25 [all_clocks]
set data_in [delete_from_list [all_inputs] [get_ports clk]]
set_input_delay  [expr {0.2 * $p}] -clock clk $data_in
set_output_delay [expr {0.2 * $p}] -clock clk [all_outputs]
set_driving_cell -lib_cell sg13cmos5l_buf_4 -pin X $data_in
set_load 0.006 [all_outputs]
set_timing_derate -early 0.95
set_timing_derate -late 1.05

proc wns {} { return [format %.3f [expr {[[lindex [find_timing_paths -path_delay max] 0] slack] * 1e9}]] }
proc fmax {} { return [format %.1f [expr {1000.0 / (16.6667 - [wns])}]] }
proc whs {} { return [format %.3f [expr {[[lindex [find_timing_paths -path_delay min] 0] slack] * 1e9}]] }
puts "as routed:                         setup WNS [wns] ns, hold WNS [whs] ns at 60 MHz (Fmax [fmax] MHz)"

# Step 1: every buf_1 inserted by the flow's fanout/wire repair (fanoutNNNN, wireNNNN) -> buf_4.
set n 0
foreach inst [get_cells -quiet {fanout* wire*}] {
  if {[get_name [get_lib_cells -of_objects $inst]] eq "sg13cmos5l_buf_1"} {
    replace_cell $inst sg13cmos5l_buf_4
    incr n
  }
}
puts "upsized $n fanout/wire buf_1 -> buf_4:   setup WNS [wns] ns, hold WNS [whs] ns (Fmax [fmax] MHz)"

# Step 2: also upsize the weak logic cells (_1 -> _2 where the library has one) on the 200
# worst setup paths.
set m 0
foreach pe [find_timing_paths -path_delay max -group_path_count 200 -endpoint_path_count 1] {
  set path [$pe path]
  foreach pin [$path pins] {
    set inst [get_cells -quiet -of_objects $pin]
    if {$inst eq ""} continue
    set lc [get_name [get_lib_cells -of_objects $inst]]
    if {[regexp {^(sg13cmos5l_\w+)_1$} $lc -> base] && [get_lib_cells -quiet */${base}_2] ne ""} {
      replace_cell $inst ${base}_2
      incr m
    }
  }
}
puts "plus $m weak cells _1 -> _2 on the 200 worst paths: setup WNS [wns] ns, hold WNS [whs] ns (Fmax [fmax] MHz)"
report_checks -path_delay max -digits 3 -fields {slew}
