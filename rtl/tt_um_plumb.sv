/*
 * Plumb — Formally Verified, Cycle-Exact 4-Lane Programmable Protocol Emulator ASIC
 * Tiny Tapeout Top-Level Pin Wrapper (`tt_um_plumb`)
 *
 * The ENTIRE 4-lane chip hierarchy (`PlumbCore` + 4x `PlumbLaneStep` +
 * `PlumbCodecStep` + 3x `PlumbPinXbar` + `PlumbEventXbar` + 4x 64x16 IMEMs +
 * 32-bit SPI loader + codec arbiter) is generated directly from Lean 4 by
 * `LambdaHDL` (`lake exe plumb-emit`).
 *
 * This thin wrapper simply adapts Tiny Tapeout's active-low `rst_n` and `ena`
 * carrier pins to `PlumbCore`'s active-high synchronous `reset` and `clock`.
 */
`default_nettype none

module tt_um_plumb (
    input  wire [7:0] ui_in,    // Dedicated inputs (ui_in[7]=CFG_MODE, [6]=SCLK, [5]=MOSI)
    output wire [7:0] uo_out,   // Dedicated outputs (phys[7:0] or host readback in cfg_mode)
    input  wire [7:0] uio_in,   // Bidirectional input pads (phys[15:8])
    output wire [7:0] uio_out,  // Bidirectional output pads (phys[15:8])
    output wire [7:0] uio_oe,   // Bidirectional output enables (forced 8'h00 in cfg_mode)
    input  wire       ena,      // Tiny Tapeout design enable (always 1 when active)
    input  wire       clk,      // System clock (50 MHz nominal)
    input  wire       rst_n     // Active-low synchronous reset
);
    wire rst = ~rst_n;
    wire _unused_ena = &{ena, 1'b0};

    PlumbCore u_core (
        .clock  (clk),
        .reset  (rst),
        .ui_in  (ui_in),
        .uio_in (uio_in),
        .uo_out (uo_out),
        .uio_out(uio_out),
        .uio_oe (uio_oe)
    );

endmodule
`default_nettype wire
