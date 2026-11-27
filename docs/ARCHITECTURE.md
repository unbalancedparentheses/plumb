# Plumb Hardware Architecture

## 1. Tiny Tapeout Interface (`tt_um_plumb`)

Plumb targets **Tiny Tapeout IHP 130nm CMOS5L** (`8×4` tiles, ~1.0 mm², ~32K logic cells, 60 MHz nominal clock):

```verilog
module tt_um_plumb (
    input  wire [7:0] ui_in,    // Dedicated inputs (ui_in[7] = cfg_mode)
    output wire [7:0] uo_out,   // Dedicated outputs (phys out 0..7)
    input  wire [7:0] uio_in,   // Bidirectional inputs (phys in 8..15)
    output wire [7:0] uio_out,  // Bidirectional outputs (phys out 8..15)
    output wire [7:0] uio_oe,   // Bidirectional OE (active high, phys out 8..15)
    input  wire       ena,      // Tiny Tapeout design enable
    input  wire       clk,      // System clock (60 MHz target)
    input  wire       rst_n     // Active-low reset
);
```

### Default Reset Pin Mapping (Identity Crossbar)
Without reprogramming the crossbar after `rst_n`:
- **Lane 0**: drives `uo_out[3:0]`, reads `ui_in[3:0]`
- **Lane 1**: drives `uo_out[7:4]`, reads `ui_in[7:4]`
- **Lane 2**: drives `uio_out[3:0]` / `uio_oe[3:0]`, reads `uio_in[3:0]` (ideal for open-drain I2C or Low-Speed USB D+/D−!)
- **Lane 3**: drives `uio_out[7:4]` / `uio_oe[7:4]`, reads `uio_in[7:4]` (ideal for MitM / SPI / second bidir bus!)

Any lane's logical inputs or outputs can be dynamically rerouted to any of the 16 physical inputs (`{uio_in, ui_in}`) or 16 physical outputs (`{uio_out, uo_out}`) via the **Pin Crossbar**.

---

## 2. Sparkle-Generated Verified Blocks

All core datapath and control blocks are written in **Sparkle (Lean 4 HDL)**, proven bit-exact against `lean/Plumb/Spec/*`, and emitted into `rtl/gen/`:

| Module | Lean Source | Generated SV | Proof Theorem |
| --- | --- | --- | --- |
| Protocol Lane (combinational step + sequential core) | `lean/Plumb/RTL/Lane.lean` | `rtl/gen/plumb_lane.sv` | `Plumb.Proofs.laneStepSig_eq_spec` & `plumbLane_eq_spec` |
| Shared CRC / LFSR / Line-Codec | `lean/Plumb/RTL/Codec.lean` | `rtl/gen/plumb_codec.sv` | `Plumb.Proofs.codecStepSig_eq_spec` + algebraic proofs |
| Pin Crossbar (16×16 in + 16×16 out/OE) | `lean/Plumb/RTL/Crossbar.lean` | `rtl/gen/plumb_crossbar.sv` | `Plumb.Proofs.crossbarSig_eq_spec` + isolation proofs |
| Inter-Lane Event Crossbar | `lean/Plumb/RTL/Crossbar.lean` | `rtl/gen/plumb_event_xbar.sv` | `Plumb.Proofs.eventXbarSig_eq_spec` |

`rtl/tt_um_plumb.sv` instantiates 4 copies of `Plumb_RTL_plumbLane`, 1 copy of `Plumb_RTL_plumbCodec`, the pin & event crossbars, the 4 × 64 × 16-bit instruction memories, and the synchronous 32-bit SPI host loader.

---

## 3. Area & Timing Budget (IHP 130nm CMOS5L, 8×4 Tiles ≈ 32K Cells)

| Block | Estimated State (FFs) | Notes |
| --- | --: | --- |
| 4 × Protocol Lanes (Sparkle) | 288 FFs | 72 FFs/lane; compact 8-bit ALU + shift + delay |
| 4 × 64 × 16-bit IMEM | 4,096 FFs | Single read port per lane; swappable for IHP SRAM macro |
| Shared Codec Engine (Sparkle) | 48 FFs | CRC5/16 + NRZI + bit-stuff + Manchester |
| Pin Crossbar Config | 128 FFs | 16×4-bit inSel + 16×4-bit outSel |
| Host SPI Loader & Mailboxes | ~96 FFs | 32-bit shift reg + 4×8-bit hostRx + lane_en |
| **Total Sequential** | **~4,656 FFs** | Leaves ample routing & combinational margin inside 32K cells |

Exact post-synthesis Yosys cell counts are measured automatically by `test/run_yosys_checks.sh`.
