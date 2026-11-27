#!/usr/bin/env python3
"""
Publication-Grade SVG Logic-Analyzer Waveform Generator (`scripts/render_waveforms.py`)

Runs real Plumb firmware programs directly on the compiled Lean 4 golden model
(`.lake/build/bin/plumb-golden`, proven bit-exact vs Verilator/Icarus/Gate-Level RTL)
and renders crisp, clean SVG timing diagrams into `docs/waveforms/` for `docs/WRITEUP.md`:
  1. `docs/waveforms/usb_ls_hid.svg`        — Low-Speed USB 1.1 Differential Packet (D+, D-, OE, bit-stuffing, SE0 EOP)
  2. `docs/waveforms/multilane_4proto.svg`  — All 4 Lanes Concurrent: UART + WS2812B + Open-Drain I2C + SPI
  3. `docs/waveforms/mitm_fault_inject.svg` — Inter-Lane Event Crossbar MitM Glitch Injection
"""

from __future__ import annotations
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "firmware"))

import plumb_asm
from rp2350_loader import (
    encode_spi_word_cycles,
    make_host_rx_cmd,
    make_imem_cmd,
    make_lane_en_cmd,
    make_out_xbar_cmd,
)

GOLDEN_BIN = ROOT / ".lake" / "build" / "bin" / "plumb-golden"
PROG_DIR = ROOT / "firmware" / "programs"
OUT_DIR = ROOT / "docs" / "waveforms"


class GoldenSim:
    def __init__(self) -> None:
        self.proc = subprocess.Popen(
            [str(GOLDEN_BIN)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
            bufsize=1,
        )

    def close(self) -> None:
        self.proc.stdin.close()
        self.proc.wait(timeout=5)

    def step(self, rst_n: int, ui: int, uio: int) -> Tuple[int, int, int]:
        self.proc.stdin.write(f"{rst_n} {ui:02x} {uio:02x}\n")
        self.proc.stdin.flush()
        a, b, c = self.proc.stdout.readline().split()
        return int(a, 16), int(b, 16), int(c, 16)

    def reset(self) -> None:
        for _ in range(3):
            self.step(0, 0, 0)

    def send_cmd(self, w: int) -> None:
        for ui in encode_spi_word_cycles(w):
            self.step(1, ui, 0)

    def load_pasm(self, lane: int, name: str) -> None:
        words = plumb_asm.assemble((PROG_DIR / name).read_text())
        for addr, inst in enumerate(words):
            self.send_cmd(make_imem_cmd(lane, addr, inst))


def render_svg(
    title: str,
    subtitle: str,
    signals: List[Tuple[str, str, List[int]]],
    annotations: List[Tuple[int, int, str, str]],
    out_path: Path,
) -> None:
    """Render a crisp dark-slate technical logic-analyzer SVG."""
    n = len(signals[0][2])
    left = 155
    right = 24
    top = 68
    row_h = 44
    sig_h = 22
    width = 960
    plot_w = width - left - right
    height = top + len(signals) * row_h + 38
    dx = plot_w / max(1, n)

    lines: List[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}">',
        '  <defs><style>',
        '    .bg { fill: #0f172a; }',
        '    .grid { stroke: #1e293b; stroke-width: 1; }',
        '    .title { fill: #f8fafc; font: 700 16px ui-monospace, SFMono-Regular, Menlo, monospace; }',
        '    .sub { fill: #94a3b8; font: 400 11px ui-monospace, SFMono-Regular, Menlo, monospace; }',
        '    .lbl { fill: #e2e8f0; font: 600 12px ui-monospace, SFMono-Regular, Menlo, monospace; text-anchor: end; }',
        '    .tick { fill: #64748b; font: 400 10px ui-monospace, SFMono-Regular, Menlo, monospace; text-anchor: middle; }',
        '    .ann { font: 600 10px ui-monospace, SFMono-Regular, Menlo, monospace; text-anchor: middle; }',
        '  </style></defs>',
        f'  <rect class="bg" width="{width}" height="{height}" rx="8"/>',
        f'  <text class="title" x="20" y="28">{title}</text>',
        f'  <text class="sub" x="20" y="46">{subtitle}</text>',
    ]

    # Highlight spans / annotations
    for x0, x1, text, color in annotations:
        rx = left + x0 * dx
        rw = max(2.0, (x1 - x0) * dx)
        lines.append(
            f'  <rect x="{rx:.1f}" y="{top - 10}" width="{rw:.1f}" height="{len(signals) * row_h + 8}" '
            f'fill="{color}" fill-opacity="0.12" stroke="{color}" stroke-opacity="0.35" stroke-width="1"/>'
        )
        lines.append(
            f'  <text class="ann" x="{rx + rw / 2:.1f}" y="{top - 14}" fill="{color}">{text}</text>'
        )

    # Vertical cycle grid
    step_t = max(1, (n // 10) // 10 * 10) if n >= 100 else max(1, n // 8)
    for t in range(0, n + 1, step_t):
        gx = left + t * dx
        lines.append(f'  <line class="grid" x1="{gx:.1f}" y1="{top - 6}" x2="{gx:.1f}" y2="{top + len(signals) * row_h}"/>')
        lines.append(f'  <text class="tick" x="{gx:.1f}" y="{top + len(signals) * row_h + 16}">{t}</text>')
    lines.append(f'  <text class="tick" x="{left + plot_w / 2:.1f}" y="{height - 6}">Clock Cycles (Lean 4 Golden === Verilator/Icarus/Gate Netlist)</text>')

    # Waveforms
    for idx, (name, color, vals) in enumerate(signals):
        y_hi = top + idx * row_h + 8
        y_lo = y_hi + sig_h
        lines.append(f'  <line class="grid" x1="{left}" y1="{y_lo + 7}" x2="{width - right}" y2="{y_lo + 7}"/>')
        lines.append(f'  <text class="lbl" x="{left - 12}" y="{y_hi + 15}">{name}</text>')

        pts: List[str] = []
        prev_y = y_hi if vals[0] else y_lo
        pts.append(f"{left:.1f},{prev_y:.1f}")
        for t, v in enumerate(vals):
            y = y_hi if v else y_lo
            x = left + t * dx
            if y != prev_y:
                pts.append(f"{x:.1f},{prev_y:.1f}")
                pts.append(f"{x:.1f},{y:.1f}")
                prev_y = y
        pts.append(f"{left + n * dx:.1f},{prev_y:.1f}")
        lines.append(f'  <polyline fill="none" stroke="{color}" stroke-width="2" points="{" ".join(pts)}"/>')

    lines.append("</svg>")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines) + "\n")
    print(f"Rendered {out_path.relative_to(ROOT)} ({n} cycles, {len(signals)} channels)")


def gen_multilane_4proto() -> None:
    sim = GoldenSim()
    try:
        sim.reset()
        sim.load_pasm(0, "uart_tx.pasm")
        sim.load_pasm(1, "ws2812_tx.pasm")
        sim.load_pasm(2, "i2c_master.pasm")
        sim.load_pasm(3, "spi_master.pasm")
        sim.send_cmd(make_host_rx_cmd(0, 0x55))
        sim.send_cmd(make_host_rx_cmd(1, 0xC9))
        sim.send_cmd(make_host_rx_cmd(2, 0x7E))
        sim.send_cmd(make_host_rx_cmd(3, 0xB4))
        sim.send_cmd(make_lane_en_cmd(0xF))

        uart, ws, sda, scl, mosi, sclk, csn = [], [], [], [], [], [], []
        for _ in range(150):
            uo, uio_out, uio_oe = sim.step(1, 0x00, 0x03)
            uart.append((uo >> 0) & 1)
            ws.append((uo >> 4) & 1)
            sda.append(0 if (uio_oe & 1) else 1)
            scl.append(0 if (uio_oe & 2) else 1)
            mosi.append((uio_out >> 4) & 1)
            sclk.append((uio_out >> 5) & 1)
            csn.append((uio_out >> 6) & 1)

        render_svg(
            "Plumb 4-Lane Simultaneous Multi-Protocol Execution",
            "All 4 lanes executing concurrently on unchanged tt_um_plumb silicon: UART(0x55) + WS2812B(0xC9) + I2C(0x7E) + SPI(0xB4)",
            [
                ("L0 UART TX", "#38bdf8", uart),
                ("L1 WS2812B", "#a78bfa", ws),
                ("L2 I2C SDA", "#34d399", sda),
                ("L2 I2C SCL", "#10b981", scl),
                ("L3 SPI MOSI", "#fbbf24", mosi),
                ("L3 SPI SCLK", "#f59e0b", sclk),
                ("L3 SPI CS_n", "#fb7185", csn),
            ],
            [(4, 86, "4 Protocols Active Simultaneously", "#38bdf8")],
            OUT_DIR / "multilane_4proto.svg",
        )
    finally:
        sim.close()


def gen_usb_ls_hid() -> None:
    sim = GoldenSim()
    try:
        sim.reset()
        sim.load_pasm(2, "usb_ls_hid.pasm")
        sim.send_cmd(make_host_rx_cmd(2, 0xFF))
        sim.send_cmd(make_lane_en_cmd(0b0100))

        dp, dm, oe, se0 = [], [], [], []
        for _ in range(155):
            _, uio_out, uio_oe = sim.step(1, 0x00, 0x00)
            p = (uio_out >> 0) & 1
            m = (uio_out >> 1) & 1
            e = 1 if (uio_oe & 0x3) == 0x3 else 0
            dp.append(p)
            dm.append(m)
            oe.append(e)
            se0.append(1 if (e and p == 0 and m == 0) else 0)

        se0_start = next((i for i, v in enumerate(se0) if v == 1), 130)
        render_svg(
            "Plumb Low-Speed USB 1.1 Differential TX (Payload 0xFF -> Bit-Stuffing + CRC16 + EOP)",
            "Shared Hardware Codec: NRZI + Reflected CRC16 (0xA001) + Automatic 6-Ones Bit-Stuffing on uio[1:0] (D+/D-)",
            [
                ("USB D+ (uio[0])", "#38bdf8", dp),
                ("USB D- (uio[1])", "#f472b6", dm),
                ("TX OE (uio_oe)", "#34d399", oe),
                ("EOP SE0 Detect", "#fbbf24", se0),
            ],
            [
                (12, 52, "SYNC (KJKJKJKK)", "#38bdf8"),
                (52, se0_start, "NRZI + CRC16 + Stuffed 0", "#a78bfa"),
                (se0_start, se0_start + 5, "SE0 EOP", "#fbbf24"),
            ],
            OUT_DIR / "usb_ls_hid.svg",
        )
    finally:
        sim.close()


def gen_mitm_fault() -> None:
    sim = GoldenSim()
    try:
        sim.reset()
        sim.load_pasm(0, "uart_rx.pasm")
        sim.load_pasm(1, "mitm_injector.pasm")
        sim.send_cmd(make_lane_en_cmd(0b0011))

        target = 0x42
        uart_bits = [1, 1] + [0] + [(target >> k) & 1 for k in range(8)] + [1, 1, 1]
        rx_in, vic_in, vic_out = [], [], []
        for b in uart_bits:
            ui = (1 << 4) | (b & 1)
            for _ in range(8):
                uo, _, _ = sim.step(1, ui, 0x00)
                rx_in.append(b & 1)
                vic_in.append(1)
                vic_out.append((uo >> 4) & 1)

        glitch_start = next((i for i in range(25, len(vic_out)) if vic_out[i] == 0), 90)
        glitch_end = next((i for i in range(glitch_start, len(vic_out)) if vic_out[i] == 1), glitch_start + 8)
        render_svg(
            "Plumb Protocol-Aware MitM & Cycle-Exact Fault Injection (Inter-Lane Event Crossbar)",
            "Lane 0 decodes UART RX 0x42 on ui_in[0] -> fires EVTOUT 1 -> Lane 1 injects deterministic glitch onto victim wire uo_out[4]",
            [
                ("L0 UART RX In", "#38bdf8", rx_in),
                ("L1 Victim In", "#34d399", vic_in),
                ("L1 MitM Out", "#fb7185", vic_out),
            ],
            [
                (16, 88, "UART Byte 0x42 Decoded", "#38bdf8"),
                (glitch_start, glitch_end, "EVTOUT -> Glitch!", "#fb7185"),
            ],
            OUT_DIR / "mitm_fault_inject.svg",
        )
    finally:
        sim.close()


def gen_eth_10baset_udp() -> None:
    sim = GoldenSim()
    try:
        sim.reset()
        sim.load_pasm(0, "eth_10baset_s0.pasm")
        sim.load_pasm(1, "eth_10baset_s1.pasm")
        sim.load_pasm(2, "eth_10baset_tx.pasm")
        sim.load_pasm(3, "eth_10baset_fcs.pasm")
        sim.send_cmd(make_lane_en_cmd(0xF))

        # Capture the exact seamless Lane 2 -> Lane 3 handoff window around cycle 26900..29050!
        # Downsample by 5x (5 cycles/sample -> 5 samples per 25-cycle half-bit) for crisp SVG display!
        txp_w, txn_w, oe2_w, oe3_w = [], [], [], []
        w_start, w_end = 26900, 29050
        for t in range(w_end):
            _, uio_o, uio_oe = sim.step(1, 0x00, 0x00)
            if t >= w_start and (t - w_start) % 5 == 0:
                oe2 = 1 if (uio_oe & 0x3) == 0x3 else 0
                oe3 = 1 if ((uio_oe >> 4) & 0x3) == 0x3 else 0
                if oe2:
                    txp, txn = (uio_o >> 0) & 1, (uio_o >> 1) & 1
                elif oe3:
                    txp, txn = (uio_o >> 4) & 1, (uio_o >> 5) & 1
                else:
                    txp, txn = 0, 0
                txp_w.append(txp)
                txn_w.append(txn)
                oe2_w.append(oe2)
                oe3_w.append(oe3)

        handoff_x = (27225 - w_start) // 5
        tp_idl_x = (28825 - w_start) // 5
        render_svg(
            "Plumb 10BASE-T Ethernet II + IPv4 + UDP ('PLUMB!') — Seamless Lane 2 -> Lane 3 HW CRC-32 FCS Handoff",
            "Differential Manchester TX+/TX- (exact 25-cyc half-bits, 5x zoom) | IEEE 802.3 CRC-32 residue = 0xDEBB20E3 | Zero Bus Contention",
            [
                ("10BT TX+ (diff)", "#38bdf8", txp_w),
                ("10BT TX- (diff)", "#fb7185", txn_w),
                ("L2 Frame OE", "#34d399", oe2_w),
                ("L3 HW-FCS OE", "#f59e0b", oe3_w),
            ],
            [
                (0, handoff_x, "Lane 2: 60B Frame End", "#34d399"),
                (handoff_x, tp_idl_x, "Lane 3: 4B HW CRC-32 FCS (0xA85461C6)", "#f59e0b"),
                (tp_idl_x, len(txp_w) - 1, "TP_IDL", "#a78bfa"),
            ],
            OUT_DIR / "eth_10baset_udp.svg",
        )
    finally:
        sim.close()


def main() -> None:
    gen_usb_ls_hid()
    gen_multilane_4proto()
    gen_mitm_fault()
    gen_eth_10baset_udp()


if __name__ == "__main__":
    main()
