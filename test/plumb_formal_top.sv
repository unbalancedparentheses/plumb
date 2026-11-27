// SymbiYosys formal wrapper instantiating `tt_um_plumb` (which contains
// `ifdef FORMAL` chip-level assertions verified by unbounded k-induction).
// Keeping this top wrapper fixes `ena = 1'b1` as on the Tiny Tapeout carrier.

module plumb_formal_top (
    input logic       clk,
    input logic       rst_n,
    input logic [7:0] ui_in,
    input logic [7:0] uio_in
);
    logic [7:0] uo_out, uio_out, uio_oe;

    tt_um_plumb dut (
        .ui_in  (ui_in),
        .uo_out (uo_out),
        .uio_in (uio_in),
        .uio_out(uio_out),
        .uio_oe (uio_oe),
        .ena    (1'b1),
        .clk    (clk),
        .rst_n  (rst_n)
    );
endmodule
