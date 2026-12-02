// ULX3S 85F (Lattice ECP5) Top-Level Wrapper for Plumb (`tt_um_plumb`)
//
// Highlights:
// - Drives onboard LEDs[7:0] from `uo_out[7:0]` for instant bring-up visibility
// - Exposes `ui_in[7:0]` on GPIO negative header `gn[7:0]` (connect RP2350 Pico 2 to gn[7:5])
// - Exposes bidirectional `uio[7:2]` on GPIO positive header `gp[7:2]`
// - Connects `uio[0..1]` directly to ULX3S onboard US2 USB D+/D- with 1.5k pull-up on D-
//   enabled for Low-Speed USB 1.5 Mbps enumeration!

`default_nettype none

module ulx3s_plumb_top (
    input  wire       clk_25mhz,
    input  wire [6:0] btn,            // btn[0] = active-low PWR/RESET
    output wire [7:0] led,            // uo_out[7:0]
    input  wire [7:0] gn,             // ui_in[7:0] (gn[7]=cfg_mode, gn[6]=sclk, gn[5]=mosi)
    inout  wire [7:2] gp,             // uio[7:2] bidirectional protocol pins
    inout  wire       usb_fpga_bd_dp, // uio[0] = USB D+ / I2C SDA
    inout  wire       usb_fpga_bd_dn, // uio[1] = USB D- / I2C SCL
    output wire       usb_fpga_pu_dp, // 0 = no pull-up on D+
    output wire       usb_fpga_pu_dn  // 1 = 1.5k pull-up on D- (Low-Speed USB!)
);

    // Plumb's firmware timing assumes a 50 MHz clock (info.yaml clock_hz); the board has 25 MHz.
    wire clk_50mhz, pll_locked;
    ulx3s_pll50 u_pll (.clkin(clk_25mhz), .clkout0(clk_50mhz), .locked(pll_locked));
    wire rst_n = btn[0] & pll_locked;
    wire [7:0] uo_out;
    wire [7:0] uio_in;
    wire [7:0] uio_out;
    wire [7:0] uio_oe;

    // Low-Speed USB 1.5k pull-up on D-
    assign usb_fpga_pu_dp = 1'b0;
    assign usb_fpga_pu_dn = 1'b1;

    // Bidirectional tristate pads for USB D+/D- (uio[0..1])
    assign usb_fpga_bd_dp = uio_oe[0] ? uio_out[0] : 1'bz;
    assign usb_fpga_bd_dn = uio_oe[1] ? uio_out[1] : 1'bz;
    assign uio_in[0]      = usb_fpga_bd_dp;
    assign uio_in[1]      = usb_fpga_bd_dn;

    // Bidirectional tristate pads for GPIO gp[7:2] (uio[7:2])
    genvar k;
    generate
        for (k = 2; k < 8; k = k + 1) begin : g_bidir
            assign gp[k]     = uio_oe[k] ? uio_out[k] : 1'bz;
            assign uio_in[k] = gp[k];
        end
    endgenerate

    assign led = uo_out;

    tt_um_plumb u_plumb (
        .ui_in  (gn),
        .uo_out (uo_out),
        .uio_in (uio_in),
        .uio_out(uio_out),
        .uio_oe (uio_oe),
        .ena    (1'b1),
        .clk    (clk_50mhz),
        .rst_n  (rst_n)
    );

endmodule
`default_nettype wire
