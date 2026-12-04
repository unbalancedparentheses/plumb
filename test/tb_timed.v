`default_nettype none
`timescale 1ns / 1ps

/* Timed gate-level testbench: the routed netlist (layout-cb02e83) with the IHP cell
   models' specify blocks, back-annotated with an SDF written by OpenSTA from the
   routed netlist + SPEF. Built and run by test/run_timed_gl.sh (make gl-timed).
   Same ports as tb.v, so test_plumb.py drives it unchanged. No waveform dump: the
   annotated netlist is ~70k instances and a dump would dominate the run time. */
module tb_timed ();

  reg clk;
  reg rst_n;
  reg ena;
  reg [7:0] ui_in;
  reg [7:0] uio_in;
  wire [7:0] uo_out;
  wire [7:0] uio_out;
  wire [7:0] uio_oe;

  tt_um_plumb user_project (
      .ui_in  (ui_in),
      .uo_out (uo_out),
      .uio_in (uio_in),
      .uio_out(uio_out),
      .uio_oe (uio_oe),
      .ena    (ena),
      .clk    (clk),
      .rst_n  (rst_n)
  );

  initial begin
    // Icarus uses only the first two arguments (and the typical field of each triple).
    $sdf_annotate(`SDF_FILE, user_project);
  end

`ifdef TIMING_MONITOR
  // Setup/hold checker generated from the SDF TIMINGCHECK entries (see run_timed_gl.sh):
  // Icarus parses $setuphold but never fires its notifier.
  timing_monitor mon ();
`endif

endmodule
`default_nettype wire
