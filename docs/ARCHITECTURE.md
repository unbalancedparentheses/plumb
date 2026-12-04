# Plumb Hardware Architecture

## 1. Tiny Tapeout Interface (`tt_um_plumb`)

Plumb targets **Tiny Tapeout IHP 130nm CMOS5L** (`8×4` tiles, ~1.0 mm², ~32K logic cells, 50–60 MHz nominal clock):

```verilog
module tt_um_plumb (
    input  wire [7:0] ui_in,    // Dedicated inputs (ui_in[7] = cfg_mode)
    output wire [7:0] uo_out,   // Dedicated outputs (phys out 0..7)
    input  wire [7:0] uio_in,   // Bidirectional inputs (phys in 8..15)
    output wire [7:0] uio_out,  // Bidirectional outputs (phys out 8..15)
    output wire [7:0] uio_oe,   // Bidirectional OE (active high, phys out 8..15)
    input  wire       ena,      // Tiny Tapeout design enable
    input  wire       clk,      // System clock (50 MHz nominal)
    input  wire       rst_n     // Active-low synchronous reset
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

## 2. Full-Chip LambdaHDL Hierarchy

The **entire** 4-lane chip hierarchy is written in **[LambdaHDL](https://github.com/unbalancedparentheses/lambda-hdl)** (deeply-embedded Lean 4 HDL), proven bit-exact against `lean/Plumb/Spec/*`, statically verified acyclic & well-typed by `LambdaHDL.Check.checkDesign` (`Plumb.Proofs.plumbDesign_wf`), and emitted directly to both **SystemVerilog** (`rtl/gen/plumb_design.sv`) and **FIRRTL 4.0** (`rtl/gen/plumb_design.fir`):

| Module | Lean Source | Synced Tiny Tapeout SV | Proof Theorem |
| --- | --- | --- | --- |
| Full 4-Lane Core (`PlumbCore`) | `lean/Plumb/RTL/System.lean` | `src/PlumbCore.sv` | `plumbDesign_wf` + `plumbCore_outputs_eq_spec` + `plumbCore_streamMode_nonhalting` + 21/21 SymbiYosys `abc pdr` |
| Protocol Lane Stepper (`PlumbLaneStep`, 4×) | `lean/Plumb/RTL/Lane.lean` | `src/PlumbLaneStep.sv` | `Plumb.Proofs.laneStepExpr_eq_spec` & `plumbLaneMod_eq_spec` |
| Non-Halting Streaming Host RX FIFO (`PlumbRxFifo`, 4×) | `lean/Plumb/RTL/Fifo.lean` | `src/PlumbRxFifo.sv` | `rxFifoStepExpr_eq_spec` + `stepRxFifo_cnt_le_4` + `stepRxFifo_fifo_ordering` |
| Shared 32-Bit CRC / LFSR / Line-Codec (`PlumbCodecStep`) | `lean/Plumb/RTL/Codec.lean` | `src/PlumbCodecStep.sv` | `Plumb.Proofs.codecStepExpr_eq_spec` & `plumbCodecMod_eq_spec` |
| Pin Crossbar (`PlumbPinXbar`, 3×: In, Out, OE) | `lean/Plumb/RTL/Crossbar.lean` | `src/PlumbPinXbar.sv` | `Plumb.Proofs.route16Expr_eq_spec` + `route16_identity` + `setSel64_readback` |
| Inter-Lane Event Crossbar (`PlumbEventXbar`) | `lean/Plumb/RTL/Crossbar.lean` | `src/PlumbEventXbar.sv` | `Plumb.Proofs.eventXbarExpr_eq_spec` |

`rtl/tt_um_plumb.sv` is a thin 41-line Tiny Tapeout pin adapter instantiating `PlumbCore` (adapting active-low `rst_n` to `PlumbCore`'s synchronous `reset`).

---

## 3. Silicon Area & Timing Budget (Real IHP 130nm CMOS5L `ihp-sg13cmos5l`, `8×4` Tiles = `1.225 mm²`)

| Block | State (FFs) | Notes |
| --- | --: | --- |
| 4 × Protocol Lanes (`PlumbLaneStep` + regs) | 288 FFs | 72 FFs/lane; compact 8-bit ALU + shift + delay |
| 4 × 64 × 16-bit IMEM (`combLUT` w/ sync reset) | 4,096 FFs | Single read port per lane; swappable for IHP SRAM macro |
| Shared 32-Bit Codec Engine (`PlumbCodecStep` + reg) | 80 FFs | IEEE 802.3 CRC-32 + USB CRC5/16 + NRZI + bit-stuff + Manchester |
| Pin Crossbar Config (`in_sel64`, `out_sel64`) | 128 FFs | 16×4-bit inSel + 16×4-bit outSel |
| 4 × Non-Halting 4-Deep Host RX FIFOs (`PlumbRxFifo`) | 156 FFs | 39 FFs/lane (4×8B circular buffer + rd/wr/cnt); live SPI streaming (`stream_en`) |
| Host SPI Loader & Control | 40 FFs | 31-bit shift reg + 5-bit cnt + `lane_en` + `rb_lane` + `stream_en` + `cfg_prev_clk` |
| 10BASE-T TX Serializer (`PlumbEthTxStep` + `eth_st`) | 83 FFs | 18-bit config + holding byte + shift byte + bit/byte/half-bit counters + bit-serial CRC-32; `+9.6k µm²` (`+0.8%` of the tile) |
| **Pre-Layout Synthesis (`sg13cmos5l_typ_1p20V_25C`)** | **4,895 FFs** | `33,368` stdcells · `479,991 µm²` (`39.2%`) · `8.47 ns` delay (`+11.53 ns` slack @ 50 MHz); slow corner `13.33 ns` (`+6.67 ns`) |
| **Post-Layout Routed GDS (`LibreLane 3.1.0.dev4`, `ihp-sg13cmos5l`), before the 10BASE-T serializer; to be re-hardened** | **4,808 FFs** | **`48,847` active cells** (`+63,207` decap/fill) · **`51.954%` routing util** · **`2.428 m` wire** · **`319,473` vias** · **`17.80 mW`** · **`0.252 mV` worst IR drop** |
| **Post-Layout Multi-Corner OpenSTA @ 50 MHz (`20.0 ns`)** | **0 violations** | **Slow (`1.08 V, 125 °C`): `+1.913 ns` setup / `+0.634 ns` hold** (`55.3 MHz` Fmax) · **Typ (`1.20 V, 25 °C`): `+6.771 ns` setup (`+8.456 ns` r2r) / `+0.305 ns` hold** (`75.6 MHz` Fmax) · **Fast (`1.32 V, -40 °C`): `+8.533 ns` setup / `+0.118 ns` hold** |
| **Physical Sign-Off (OpenROAD + Magic + Netgen)** | **100% Clean** | **`0` OpenROAD DRC · `0` Magic DRC · `0` illegal overlaps · `0` antenna violations · `0` Netgen LVS errors · `0` Verilator/Yosys warnings** |

![Plumb Routed IHP 130nm CMOS5L Die Shot](./layout/gds_render.png)

Reproduce pre-layout IHP 130nm CMOS5L synthesis locally with `make synth-ihp` (`scripts/synth_ihp_cmos5l.sh`), or full routed GDS via Tiny Tapeout LibreLane (`tt_tool.py --harden --pdk ihp-sg13cmos5l`). Full post-layout metrics, cell breakdown, and lint logs are archived in [`docs/layout/`](./layout/).
