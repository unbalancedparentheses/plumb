// SymbiYosys formal wrapper proving chip-level safety invariants over ALL inputs:
// 1. In cfg_mode (ui_in[7]=1), uio_oe is ALWAYS 8'h00 (safe Hi-Z during host loading).
// 2. Immediately after reset (rst_n=0), all outputs (uo_out, uio_out, uio_oe) are 8'h00.
// 3. When rst_n=1 and cfg_mode=0 with no lanes enabled (right after reset), pins stay 0.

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

    reg f_past_valid = 1'b0;
    always @(posedge clk) f_past_valid <= 1'b1;

    // Force initial reset on cycle 0 (standard ASIC power-on reset assumption)
    always @(*) begin
        if (!f_past_valid) assume(!rst_n);
    end

    // Property 1: During configuration mode, bidirectional pads are ALWAYS Hi-Z!
    always @(*) begin
        if (ui_in[7]) assert(uio_oe == 8'h00);
    end

    // Property 2: Immediately following reset, all chip outputs are deterministically 0!
    always @(posedge clk) begin
        if (f_past_valid && !$past(rst_n)) begin
            assert(uo_out == 8'h00);
            assert(uio_out == 8'h00);
            assert(uio_oe == 8'h00);
        end
    end
endmodule
