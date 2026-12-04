# Static timing analysis of the ROUTED Tiny Tapeout netlist (layout-cb02e83) with its
# extracted parasitics, for one IHP SG13CMOS5L Liberty corner. Driven by
# test/run_timed_gl.sh; run by hand as
#   LIB=... NETLIST=... SPEF=... CORNER=slow OUT=build/timed_gl sta -no_splash -exit scripts/sta_routed.tcl
#
# Constraints mirror LibreLane's default SDC as used by the Tiny Tapeout flow
# (docs/TIMING_GL.md, "Constraints"): propagated clock (post-CTS), 0.25 ns clock
# uncertainty, 5 % timing derate, input/output external delay = 20 % of the period,
# inputs driven by a buf_4, 6 fF output load. The TT mux/IO pads are outside this macro and NOT modelled.
#
# Outputs, in $OUT:
#   sta_<corner>.rpt   worst paths (setup and hold) and slack per path class
#   sta_<corner>.csv   one line: corner, slacks at 50 MHz, Fmax per path class
#   tt_um_plumb_<corner>.sdf   SDF 3.0 back-annotation for the timed gate-level sim

set lib     $::env(LIB)
set netlist $::env(NETLIST)
set spef    $::env(SPEF)
set corner  $::env(CORNER)
set out     $::env(OUT)
set period  [expr {[info exists ::env(PERIOD)] ? $::env(PERIOD) : 20.0}]

read_liberty $lib
read_verilog $netlist
link_design tt_um_plumb
read_spef $spef

set data_in [delete_from_list [all_inputs] [get_ports clk]]
proc constrain {p} {
  global data_in
  create_clock -name clk -period $p [get_ports clk]
  set_propagated_clock [all_clocks]
  set_clock_uncertainty 0.25 [all_clocks]
  set_input_delay  [expr {0.2 * $p}] -clock clk $data_in
  set_output_delay [expr {0.2 * $p}] -clock clk [all_outputs]
}
constrain $period
set_driving_cell -lib_cell sg13cmos5l_buf_4 -pin X $data_in
set_load 0.006 [all_outputs]
# LibreLane's TIME_DERATING_CONSTRAINT (5 %): late paths 5 % slower, early 5 % faster.
# With it, the 50 MHz slacks match the flow's own docs/layout/metrics.json.
set_timing_derate -early 0.95
set_timing_derate -late 1.05

# Worst slack (ns) of a path class; "NA" if the class is empty.
proc ws {args} {
  set pe [lindex [eval find_timing_paths $args] 0]
  if {$pe eq ""} { return NA }
  return [format %.3f [expr {[$pe slack] * 1e9}]]
}
set classes {
  r2r {-from [all_registers -clock_pins] -to [all_registers -data_pins]}
  i2r {-from [all_inputs] -to [all_registers -data_pins]}
  r2o {-from [all_registers -clock_pins] -to [all_outputs]}
  i2o {-from [all_inputs] -to [all_outputs]}
}
proc slacks {delay} {
  global classes
  set r {}
  foreach {name sel} $classes {
    dict set r $name [eval ws $sel -path_delay $delay]
  }
  return $r
}
set setup [slacks max]
set hold  [slacks min]

# Fmax per class. Slack is affine in the period: register-to-register paths gain the
# whole period change, IO paths 0.8x of it (external delays are 20 % of the period at
# each end; an in->out path loses 40 %). Fmax solves slack(P) = 0 from the slack at
# $period, then is confirmed by re-timing at that period (that slack must be ~0).
set frac {r2r 1.0 i2r 0.8 r2o 0.8 i2o 0.6}
set fmax {}
foreach {name sel} $classes {
  set s [dict get $setup $name]
  if {$s eq "NA"} { dict set fmax $name NA; continue }
  set p [expr {$period - $s / [dict get $frac $name]}]
  dict set fmax $name [format %.1f [expr {1000.0 / $p}]]
}
set pmin [expr {1000.0 / [tcl::mathfunc::min {*}[lmap {k v} $fmax {expr {$v eq "NA" ? 1e9 : $v}}]]}]

set rpt [open $out/sta_$corner.rpt w]
puts $rpt "corner $corner  lib [file tail $lib]  period $period ns"
foreach k {r2r i2r r2o i2o} {
  puts $rpt [format "%-4s setup slack %8s ns  hold slack %8s ns  Fmax %7s MHz" \
    $k [dict get $setup $k] [dict get $hold $k] [dict get $fmax $k]]
}
close $rpt

constrain $pmin
set check [format %.3f [expr {[[lindex [find_timing_paths -path_delay max] 0] slack] * 1e9}]]
constrain 16.6667
set s60 [slacks max]
constrain $period

set rpt [open $out/sta_$corner.rpt a]
puts $rpt [format "chip Fmax %.1f MHz (worst slack re-timed at %.3f ns: %s ns)" [expr {1000.0 / $pmin}] $pmin $check]
puts $rpt "setup slack at 60 MHz (16.667 ns): $s60"
close $rpt

report_checks -path_delay max -fields {fanout cap slew net} -digits 3 >> $out/sta_$corner.rpt
report_checks -path_delay max -from [all_inputs] -to [all_registers -data_pins] -fields {net} -digits 3 >> $out/sta_$corner.rpt
report_checks -path_delay max -to [all_outputs] -fields {net} -digits 3 >> $out/sta_$corner.rpt
report_checks -path_delay min -digits 3 >> $out/sta_$corner.rpt
report_check_types -max_slew -max_capacitance -violators >> $out/sta_$corner.rpt

set csv [open $out/sta_$corner.csv w]
puts $csv [join [list $corner \
  [dict get $setup r2r] [dict get $setup i2r] [dict get $setup r2o] [dict get $setup i2o] \
  [dict get $hold r2r] [dict get $hold i2r] [dict get $hold r2o] [dict get $hold i2o] \
  [dict get $fmax r2r] [dict get $fmax i2r] [dict get $fmax r2o] [dict get $fmax i2o] \
  [format %.1f [expr {1000.0 / $pmin}]] $check \
  [dict get $s60 r2r] [dict get $s60 i2r] [dict get $s60 r2o] [dict get $s60 i2o]] ,]
close $csv

# The SDF holds the cell and wire delays themselves; derating and uncertainty are STA
# margins and are not written into it.
write_sdf -digits 4 -no_timestamp $out/tt_um_plumb_$corner.sdf
