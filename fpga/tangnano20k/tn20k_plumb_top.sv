// Tang Nano 20K (Gowin GW2AR-18) top-level wrapper for Plumb (`tt_um_plumb`).
//
// Clock: the board's 27 MHz oscillator (pin 4) goes through an rPLL to 49.5 MHz
// (27 * 11 / 6). Plumb's firmware assumes 50 MHz; 49.5 MHz is 1% slow, which every
// protocol here tolerates, and makes low-speed USB at 33 cycles/bit exactly 1.5 Mbit/s.
//
// Low-speed USB on uio[0] (D+) / uio[1] (D-) needs, on the breadboard:
//   - 1.5 kOhm from D- to 3.3 V (announces a low-speed device)
//   - 22-33 Ohm in series on D+ and D-
//   - a USB isolator between the board and the PC is strongly recommended.

`default_nettype none

module tn20k_plumb_top (
    input  wire       clk_27mhz,
    input  wire       btn_rst,     // user button, high when pressed (see .cst)
    output wire [5:0] led,         // active-low onboard LEDs: show uo_out[5:0]
    input  wire [7:0] ui_in,       // ui_in[7]=cfg_mode, [6]=cfg_sclk, [5]=cfg_mosi (from the Pico)
    output wire [7:0] uo_out,
    inout  wire [7:0] uio
);

    wire clk_plumb, pll_locked;

    rPLL #(
        .FCLKIN("27"),
        .DYN_IDIV_SEL("false"), .IDIV_SEL(5),    // 27 / 6  = 4.5 MHz PFD
        .DYN_FBDIV_SEL("false"), .FBDIV_SEL(10), // 4.5 * 11 = 49.5 MHz
        .DYN_ODIV_SEL("false"), .ODIV_SEL(16),   // VCO = 49.5 * 16 = 792 MHz
        .PSDA_SEL("0000"), .DYN_DA_EN("true"), .DUTYDA_SEL("1000"),
        .CLKOUT_FT_DIR(1'b1), .CLKOUTP_FT_DIR(1'b1),
        .CLKOUT_DLY_STEP(0), .CLKOUTP_DLY_STEP(0),
        .CLKFB_SEL("internal"),
        .CLKOUT_BYPASS("false"), .CLKOUTP_BYPASS("false"), .CLKOUTD_BYPASS("false"),
        .DYN_SDIV_SEL(2), .CLKOUTD_SRC("CLKOUT"), .CLKOUTD3_SRC("CLKOUT"),
        .DEVICE("GW2AR-18C")
    ) u_pll (
        .CLKOUT(clk_plumb), .LOCK(pll_locked),
        .CLKOUTP(), .CLKOUTD(), .CLKOUTD3(),
        .RESET(1'b0), .RESET_P(1'b0),
        .CLKIN(clk_27mhz), .CLKFB(1'b0),
        .FBDSEL(6'b0), .IDSEL(6'b0), .ODSEL(6'b0),
        .PSDA(4'b0), .DUTYDA(4'b0), .FDLY(4'b0)
    );

    wire rst_n = ~btn_rst & pll_locked;

    wire [7:0] uio_in, uio_out, uio_oe;

    genvar k;
    generate
        for (k = 0; k < 8; k = k + 1) begin : g_bidir
            assign uio[k]    = uio_oe[k] ? uio_out[k] : 1'bz;
            assign uio_in[k] = uio[k];
        end
    endgenerate

    assign led = ~uo_out[5:0];

    tt_um_plumb u_plumb (
        .ui_in  (ui_in),
        .uo_out (uo_out),
        .uio_in (uio_in),
        .uio_out(uio_out),
        .uio_oe (uio_oe),
        .ena    (1'b1),
        .clk    (clk_plumb),
        .rst_n  (rst_n)
    );

endmodule
`default_nettype wire
