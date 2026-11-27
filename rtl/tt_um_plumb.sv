// Plumb: Formally Verified, Cycle-Exact 4-Lane Protocol Emulator ASIC
// Top-level Tiny Tapeout IHP 130nm CMOS5L wrapper (8x4 tiles)
//
// Core datapath & routing modules are generated directly from Lean 4 / Sparkle:
//   - rtl/gen/plumb_lane.sv       (Plumb_RTL_plumbLane)       x 4
//   - rtl/gen/plumb_codec.sv      (Plumb_RTL_plumbCodec)      x 1
//   - rtl/gen/plumb_codec_step.sv (Plumb_RTL_codecStepSig)    x 1
//   - rtl/gen/plumb_pin_xbar.sv   (Plumb_RTL_route16Sig)      x 3 (in, out, oe)
//   - rtl/gen/plumb_event_xbar.sv (Plumb_RTL_eventXbarSig)    x 1

`default_nettype none

module tt_um_plumb (
    input  wire [7:0] ui_in,    // Dedicated inputs (ui_in[7]=cfg_mode, [6]=cfg_sclk, [5]=cfg_mosi)
    output wire [7:0] uo_out,   // Dedicated outputs (phys out 0..7; or host readback in cfg_mode)
    input  wire [7:0] uio_in,   // Bidirectional inputs (phys in 8..15)
    output wire [7:0] uio_out,  // Bidirectional outputs (phys out 8..15)
    output wire [7:0] uio_oe,   // Bidirectional output enables (active high)
    input  wire       ena,      // Tiny Tapeout design enable
    input  wire       clk,      // System clock (60 MHz target)
    input  wire       rst_n     // Active-low reset
);

    wire rst = ~rst_n;

    // =========================================================================
    // Host SPI Configuration Interface
    // =========================================================================
    wire cfg_mode = ui_in[7];
    wire cfg_sclk = ui_in[6];
    wire cfg_mosi = ui_in[5];

    reg        cfg_prev_clk;
    reg [30:0] cfg_shift;
    reg [4:0]  cfg_bit_cnt;

    wire        cfg_rising  = cfg_mode && cfg_sclk && !cfg_prev_clk;
    wire [31:0] cfg_next_w  = {cfg_shift, cfg_mosi};
    wire        cfg_commit  = cfg_rising && (cfg_bit_cnt == 5'd31);
    wire [3:0]  cfg_opcode  = cfg_next_w[31:28];
    wire        soft_rst    = cfg_commit && (cfg_opcode == 4'h6);

    // =========================================================================
    // Instruction Memories (4 x 64 x 16-bit), Crossbar Config & Host Mailboxes
    // =========================================================================
    reg [15:0] imem0 [0:63];
    reg [15:0] imem1 [0:63];
    reg [15:0] imem2 [0:63];
    reg [15:0] imem3 [0:63];

    reg [63:0] in_sel64;
    reg [63:0] out_sel64;
    reg [3:0]  lane_en;
    reg [7:0]  host_rx0, host_rx1, host_rx2, host_rx3;
    reg [3:0]  host_rx_vld;
    reg [1:0]  rb_lane;

    // =========================================================================
    // Sparkle-Generated Lanes, Pin Crossbar, Event Crossbar & Shared Codec
    // =========================================================================
    wire [71:0] lane0_st, lane1_st, lane2_st, lane3_st;

    wire [5:0]  pc0 = lane0_st[5:0];
    wire [5:0]  pc1 = lane1_st[5:0];
    wire [5:0]  pc2 = lane2_st[5:0];
    wire [5:0]  pc3 = lane3_st[5:0];

    wire [15:0] inst0 = imem0[pc0];
    wire [15:0] inst1 = imem1[pc1];
    wire [15:0] inst2 = imem2[pc2];
    wire [15:0] inst3 = imem3[pc3];

    wire en0 = (!cfg_mode) && lane_en[0];
    wire en1 = (!cfg_mode) && lane_en[1];
    wire en2 = (!cfg_mode) && lane_en[2];
    wire en3 = (!cfg_mode) && lane_en[3];

    // Pin Crossbar (Inputs: physical 16 -> logical 4x4)
    wire [15:0] phys_in = {uio_in, ui_in};
    wire [15:0] routed_in;

    Plumb_RTL_route16Sig u_in_xbar (
        ._gen_src   (phys_in),
        ._gen_sel64 (in_sel64),
        .out        (routed_in)
    );

    wire [3:0] in0 = routed_in[3:0];
    wire [3:0] in1 = routed_in[7:4];
    wire [3:0] in2 = routed_in[11:8];
    wire [3:0] in3 = routed_in[15:12];

    // Inter-Lane Event Crossbar
    wire [3:0] evt0 = lane0_st[57:54];
    wire [3:0] evt1 = lane1_st[57:54];
    wire [3:0] evt2 = lane2_st[57:54];
    wire [3:0] evt3 = lane3_st[57:54];
    wire [3:0] evt_bus;

    Plumb_RTL_eventXbarSig u_evt_xbar (
        ._gen_e0 (evt0),
        ._gen_e1 (evt1),
        ._gen_e2 (evt2),
        ._gen_e3 (evt3),
        .out     (evt_bus)
    );

    // Helper function to select register rd from packed r3..r0 slice [37:6]
    function automatic [7:0] lane_reg(input [31:0] regs, input [1:0] idx);
        case (idx)
            2'd0: lane_reg = regs[7:0];
            2'd1: lane_reg = regs[15:8];
            2'd2: lane_reg = regs[23:16];
            default: lane_reg = regs[31:24];
        endcase
    endfunction

    // Shared Codec Priority Arbitration (Lane 0 > 1 > 2 > 3)
    wire codec_req0 = en0 && (lane0_st[53:46] == 8'd0) && (inst0[15:12] == 4'hE);
    wire codec_req1 = en1 && (lane1_st[53:46] == 8'd0) && (inst1[15:12] == 4'hE);
    wire codec_req2 = en2 && (lane2_st[53:46] == 8'd0) && (inst2[15:12] == 4'hE);
    wire codec_req3 = en3 && (lane3_st[53:46] == 8'd0) && (inst3[15:12] == 4'hE);

    wire       codec_valid = codec_req0 || codec_req1 || codec_req2 || codec_req3;
    wire [3:0] codec_cmd   = codec_req0 ? inst0[3:0] :
                             codec_req1 ? inst1[3:0] :
                             codec_req2 ? inst2[3:0] : inst3[3:0];
    wire [7:0] codec_data  = codec_req0 ? lane_reg(lane0_st[37:6], inst0[11:10]) :
                             codec_req1 ? lane_reg(lane1_st[37:6], inst1[11:10]) :
                             codec_req2 ? lane_reg(lane2_st[37:6], inst2[11:10]) :
                                          lane_reg(lane3_st[37:6], inst3[11:10]);
    wire       codec_bit   = codec_req0 ? lane0_st[62] :
                             codec_req1 ? lane1_st[62] :
                             codec_req2 ? lane2_st[62] : lane3_st[62];

    wire [47:0] codec_state;
    wire [65:0] codec_step_out;
    wire [17:0] codec_resp = codec_step_out[65:48];

    Plumb_RTL_plumbCodec u_codec (
        ._gen_softRst (soft_rst),
        ._gen_valid   (codec_valid),
        ._gen_cmd     (codec_cmd),
        ._gen_dataIn  (codec_data),
        ._gen_bitIn   (codec_bit),
        .clk          (clk),
        .rst          (rst),
        .out          (codec_state)
    );

    Plumb_RTL_codecStepSig u_codec_comb (
        ._gen_valid     (codec_valid),
        ._gen_stateBits (codec_state),
        ._gen_cmd       (codec_cmd),
        ._gen_dataIn    (codec_data),
        ._gen_bitIn     (codec_bit),
        .out            (codec_step_out)
    );

    // 4 x Sparkle-Generated Protocol Lanes
    Plumb_RTL_plumbLane u_lane0 (
        ._gen_softRst   (soft_rst),
        ._gen_en        (en0),
        ._gen_inst      (inst0),
        ._gen_inPin     (in0),
        ._gen_evtIn     (evt_bus),
        ._gen_hostRx    (host_rx0),
        ._gen_hostRxVld (host_rx_vld[0]),
        ._gen_crespBits (codec_resp),
        .clk            (clk),
        .rst            (rst),
        .out            (lane0_st)
    );

    Plumb_RTL_plumbLane u_lane1 (
        ._gen_softRst   (soft_rst),
        ._gen_en        (en1),
        ._gen_inst      (inst1),
        ._gen_inPin     (in1),
        ._gen_evtIn     (evt_bus),
        ._gen_hostRx    (host_rx1),
        ._gen_hostRxVld (host_rx_vld[1]),
        ._gen_crespBits (codec_resp),
        .clk            (clk),
        .rst            (rst),
        .out            (lane1_st)
    );

    Plumb_RTL_plumbLane u_lane2 (
        ._gen_softRst   (soft_rst),
        ._gen_en        (en2),
        ._gen_inst      (inst2),
        ._gen_inPin     (in2),
        ._gen_evtIn     (evt_bus),
        ._gen_hostRx    (host_rx2),
        ._gen_hostRxVld (host_rx_vld[2]),
        ._gen_crespBits (codec_resp),
        .clk            (clk),
        .rst            (rst),
        .out            (lane2_st)
    );

    Plumb_RTL_plumbLane u_lane3 (
        ._gen_softRst   (soft_rst),
        ._gen_en        (en3),
        ._gen_inst      (inst3),
        ._gen_inPin     (in3),
        ._gen_evtIn     (evt_bus),
        ._gen_hostRx    (host_rx3),
        ._gen_hostRxVld (host_rx_vld[3]),
        ._gen_crespBits (codec_resp),
        .clk            (clk),
        .rst            (rst),
        .out            (lane3_st)
    );

    // Pin Crossbar (Outputs & OE: logical 4x4 -> physical 16)
    wire [15:0] all_out = {lane3_st[41:38], lane2_st[41:38], lane1_st[41:38], lane0_st[41:38]};
    wire [15:0] all_oe  = {lane3_st[45:42], lane2_st[45:42], lane1_st[45:42], lane0_st[45:42]};
    wire [15:0] phys_out;
    wire [15:0] phys_oe;

    Plumb_RTL_route16Sig u_out_xbar (
        ._gen_src   (all_out),
        ._gen_sel64 (out_sel64),
        .out        (phys_out)
    );

    Plumb_RTL_route16Sig u_oe_xbar (
        ._gen_src   (all_oe),
        ._gen_sel64 (out_sel64),
        .out        (phys_oe)
    );

    // Host TX Readback Multiplexer
    wire [7:0] rb_byte =
        (rb_lane == 2'd0) ? lane0_st[70:63] :
        (rb_lane == 2'd1) ? lane1_st[70:63] :
        (rb_lane == 2'd2) ? lane2_st[70:63] :
                            lane3_st[70:63];

    assign uo_out  = cfg_mode ? rb_byte : phys_out[7:0];
    assign uio_out = phys_out[15:8];
    assign uio_oe  = cfg_mode ? 8'h00 : phys_oe[15:8];

    wire _unused = &{ena, codec_step_out[47:0], phys_oe[7:0],
                     lane0_st[71], lane0_st[61:58],
                     lane1_st[71], lane1_st[61:58],
                     lane2_st[71], lane2_st[61:58],
                     lane3_st[71], lane3_st[61:58], 1'b0};

    // Pop detection for host_rx_vld clearing
    wire pop0 = en0 && (lane0_st[53:46] == 8'd0) && (inst0[15:12] == 4'hF) && (inst0[9:8] == 2'd1);
    wire pop1 = en1 && (lane1_st[53:46] == 8'd0) && (inst1[15:12] == 4'hF) && (inst1[9:8] == 2'd1);
    wire pop2 = en2 && (lane2_st[53:46] == 8'd0) && (inst2[15:12] == 4'hF) && (inst2[9:8] == 2'd1);
    wire pop3 = en3 && (lane3_st[53:46] == 8'd0) && (inst3[15:12] == 4'hF) && (inst3[9:8] == 2'd1);

    // =========================================================================
    // Sequential Control, IMEM, Crossbar & Host Loader Registers
    // =========================================================================
    integer i;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            cfg_prev_clk <= 1'b0;
            cfg_shift    <= 31'h0;
            cfg_bit_cnt  <= 5'd0;
            in_sel64     <= 64'hFEDCBA9876543210;
            out_sel64    <= 64'hFEDCBA9876543210;
            lane_en      <= 4'h0;
            host_rx0     <= 8'h00;
            host_rx1     <= 8'h00;
            host_rx2     <= 8'h00;
            host_rx3     <= 8'h00;
            host_rx_vld  <= 4'h0;
            rb_lane      <= 2'd0;
            for (i = 0; i < 64; i = i + 1) begin
                imem0[i] <= 16'h0000;
                imem1[i] <= 16'h0000;
                imem2[i] <= 16'h0000;
                imem3[i] <= 16'h0000;
            end
        end else if (cfg_mode) begin
            cfg_prev_clk <= cfg_sclk;
            if (cfg_rising) begin
                if (cfg_bit_cnt == 5'd31) begin
                    cfg_shift   <= 31'h0;
                    cfg_bit_cnt <= 5'd0;
                    case (cfg_opcode)
                        4'h1: begin // Write IMEM
                            case (cfg_next_w[25:24])
                                2'd0: imem0[cfg_next_w[21:16]] <= cfg_next_w[15:0];
                                2'd1: imem1[cfg_next_w[21:16]] <= cfg_next_w[15:0];
                                2'd2: imem2[cfg_next_w[21:16]] <= cfg_next_w[15:0];
                                2'd3: imem3[cfg_next_w[21:16]] <= cfg_next_w[15:0];
                            endcase
                        end
                        4'h2: lane_en <= cfg_next_w[3:0];
                        4'h3: out_sel64[cfg_next_w[19:16]*4 +: 4] <= cfg_next_w[3:0];
                        4'h4: in_sel64[cfg_next_w[19:16]*4 +: 4]  <= cfg_next_w[3:0];
                        4'h5: begin // Push Host RX Byte
                            case (cfg_next_w[25:24])
                                2'd0: begin host_rx0 <= cfg_next_w[7:0]; host_rx_vld[0] <= 1'b1; end
                                2'd1: begin host_rx1 <= cfg_next_w[7:0]; host_rx_vld[1] <= 1'b1; end
                                2'd2: begin host_rx2 <= cfg_next_w[7:0]; host_rx_vld[2] <= 1'b1; end
                                2'd3: begin host_rx3 <= cfg_next_w[7:0]; host_rx_vld[3] <= 1'b1; end
                            endcase
                        end
                        4'h7: rb_lane <= cfg_next_w[1:0];
                        default: ;
                    endcase
                end else begin
                    cfg_shift   <= cfg_next_w[30:0];
                    cfg_bit_cnt <= cfg_bit_cnt + 5'd1;
                end
            end
        end else begin
            cfg_prev_clk <= 1'b0;
            cfg_shift    <= 31'h0;
            cfg_bit_cnt  <= 5'd0;
            if (pop0) host_rx_vld[0] <= 1'b0;
            if (pop1) host_rx_vld[1] <= 1'b0;
            if (pop2) host_rx_vld[2] <= 1'b0;
            if (pop3) host_rx_vld[3] <= 1'b0;
        end
    end

`ifdef FORMAL
    reg f_past_valid = 1'b0;
    always @(posedge clk) f_past_valid <= 1'b1;

    always @(*) begin
        if (!f_past_valid) assume(!rst_n);
        // Property 1: During configuration mode, bidirectional pads are ALWAYS Hi-Z!
        if (ui_in[7]) assert(uio_oe == 8'h00);
    end

    always @(posedge clk) begin
        // Property 2: Immediately after reset, outputs=0, crossbars=identity, lanes disabled!
        if (f_past_valid && !$past(rst_n)) begin
            assert(uo_out    == 8'h00);
            assert(uio_out   == 8'h00);
            assert(uio_oe    == 8'h00);
            assert(in_sel64  == 64'hFEDCBA9876543210);
            assert(out_sel64 == 64'hFEDCBA9876543210);
            assert(lane_en   == 4'h0);
        end
        // Property 3 & 4: Config immutability & ALL-4-LANE disabled-lane isolation during run mode!
        if (f_past_valid && $past(rst_n) && rst_n && !$past(ui_in[7])) begin
            assert($stable(in_sel64));
            assert($stable(out_sel64));
            assert($stable(lane_en));
            assert($stable(imem0[0]));
            if (!$past(lane_en[0])) assert($stable(lane0_st));
            if (!$past(lane_en[1])) assert($stable(lane1_st));
            if (!$past(lane_en[2])) assert($stable(lane2_st));
            if (!$past(lane_en[3])) assert($stable(lane3_st));
        end
    end
`endif

endmodule
`default_nettype wire
