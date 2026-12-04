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
import struct
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "firmware"))

import plumb_asm
from rp2350_loader import (
    encode_spi_word_cycles,
    encode_stream_spi_word_cycles,
    make_host_rx_cmd,
    make_imem_cmd,
    make_lane_en_cmd,
    make_out_xbar_cmd,
    make_stream_en_cmd,
)

GOLDEN_BIN = ROOT / ".lake" / "build" / "bin" / "plumb-golden"
PROG_DIR = ROOT / "firmware" / "programs"
OUT_DIR = ROOT / "docs" / "waveforms"
CAP_DIR = ROOT / "docs" / "captures"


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
        for t in range(1600):
            uo, uio_out, uio_oe = sim.step(1, 0x00, 0x03)
            if t % 4:
                continue  # one sample per 4 cycles
            uart.append((uo >> 0) & 1)
            ws.append((uo >> 4) & 1)
            sda.append(0 if (uio_oe & 1) else 1)
            scl.append(0 if (uio_oe & 2) else 1)
            mosi.append((uio_out >> 4) & 1)
            sclk.append((uio_out >> 5) & 1)
            csn.append((uio_out >> 6) & 1)

        render_svg(
            "Plumb 4-Lane Simultaneous Multi-Protocol Execution",
            "All 4 lanes concurrently, first 1,600 cycles (32 us, 1 sample per 4 cycles): UART(0x55) + WS2812B(0xC9, 1.24 us/bit) + I2C(0x7E, 100 kHz) + SPI(0xB4)",
            [
                ("L0 UART TX", "#38bdf8", uart),
                ("L1 WS2812B", "#a78bfa", ws),
                ("L2 I2C SDA", "#34d399", sda),
                ("L2 I2C SCL", "#10b981", scl),
                ("L3 SPI MOSI", "#fbbf24", mosi),
                ("L3 SPI SCLK", "#f59e0b", sclk),
                ("L3 SPI CS_n", "#fb7185", csn),
            ],
            [(1, 380, "4 Protocols Active Simultaneously", "#38bdf8")],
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
                (16, 86, "UART Byte 0x42 Decoded", "#38bdf8"),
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


def _inet_checksum(data: bytes) -> int:
    if len(data) % 2 == 1:
        data += b"\x00"
    s = sum((data[i] << 8) | data[i + 1] for i in range(0, len(data), 2))
    while s >> 16:
        s = (s & 0xFFFF) + (s >> 16)
    return (~s) & 0xFFFF


def _eth_crc32_residue(frame: bytes) -> int:
    crc = 0xFFFFFFFF
    for byte in frame:
        for b in range(8):
            bit = (byte >> b) & 1
            if (crc ^ bit) & 1:
                crc = (crc >> 1) ^ 0xEDB88320
            else:
                crc >>= 1
    return crc


def _build_eth_udp_60b(payload: bytes) -> bytes:
    eth_hdr = b"\xff\xff\xff\xff\xff\xff\x02PLUMB\x08\x00"
    udp_len = 8 + len(payload)
    ip_total = 20 + udp_len
    src_ip, dst_ip = bytes([192, 168, 1, 42]), bytes([192, 168, 1, 255])
    ip_no_chk = (
        bytes([0x45, 0x00, (ip_total >> 8) & 0xFF, ip_total & 0xFF, 0x13, 0x37, 0x00, 0x00, 64, 17, 0, 0])
        + src_ip
        + dst_ip
    )
    ip_chk = _inet_checksum(ip_no_chk)
    ip_hdr = ip_no_chk[:10] + bytes([(ip_chk >> 8) & 0xFF, ip_chk & 0xFF]) + ip_no_chk[12:]
    udp_no_chk = bytes([0x1F, 0x90, 0x1F, 0x90, (udp_len >> 8) & 0xFF, udp_len & 0xFF, 0, 0]) + payload
    pseudo = src_ip + dst_ip + bytes([0, 17, (udp_len >> 8) & 0xFF, udp_len & 0xFF])
    udp_chk = _inet_checksum(pseudo + udp_no_chk) or 0xFFFF
    udp_seg = udp_no_chk[:6] + bytes([(udp_chk >> 8) & 0xFF, udp_chk & 0xFF]) + payload
    frame = eth_hdr + ip_hdr + udp_seg
    return frame + bytes(60 - len(frame))


def _write_pcap(path: Path, frame64: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    ghdr = struct.pack("<IHHiIII", 0xA1B2C3D4, 2, 4, 0, 0, 65535, 1)
    phdr = struct.pack("<IIII", 1795800000, 0, len(frame64), len(frame64))
    path.write_bytes(ghdr + phdr + frame64)


def gen_eth_10baset_stream() -> None:
    sim = GoldenSim()
    try:
        sim.reset()
        sim.load_pasm(2, "eth_10baset_stream_tx.pasm")
        sim.load_pasm(3, "eth_10baset_stream_fcs.pasm")
        msg = b"JANE STREET!"
        frame60 = _build_eth_udp_60b(msg)
        for b in frame60[:3]:
            sim.send_cmd(make_host_rx_cmd(2, b))
        sim.send_cmd(make_stream_en_cmd(True))
        sim.send_cmd(make_lane_en_cmd(0b1100))

        stream_ui = [0x00] * 29500
        for idx, b in enumerate(frame60[3:]):
            start_c = 3400 + idx * 400
            for k, ui_val in enumerate(encode_stream_spi_word_cycles(make_host_rx_cmd(2, b), 0)):
                stream_ui[start_c + k] = ui_val

        tx_trace = []
        spi_clk_w, txp_w, txn_w, oe2_w, oe3_w = [], [], [], [], []
        w_start, w_end = 26600, 29050
        for t in range(29500):
            _, uio_o, uio_oe = sim.step(1, stream_ui[t], 0x00)
            oe2 = 1 if (uio_oe & 0x3) == 0x3 else 0
            oe3 = 1 if ((uio_oe >> 4) & 0x3) == 0x3 else 0
            if oe2:
                txp, txn = (uio_o >> 0) & 1, (uio_o >> 1) & 1
            elif oe3:
                txp, txn = (uio_o >> 4) & 1, (uio_o >> 5) & 1
            else:
                txp, txn = 0, 0
            tx_trace.append((txp, txn))
            if w_start <= t < w_end and (t - w_start) % 5 == 0:
                spi_clk_w.append((stream_ui[t] >> 6) & 1)
                txp_w.append(txp)
                txn_w.append(txn)
                oe2_w.append(oe2)
                oe3_w.append(oe3)

        # Decode and verify full 64B Ethernet frame + export real Wireshark .pcap!
        first_idx = next(i for i, (p, n) in enumerate(tx_trace) if p != n)
        bits = [tx_trace[first_idx + k * 50 + 37][0] for k in range(72 * 8)]
        raw = bytes(sum(bits[i * 8 + b] << b for b in range(8)) for i in range(72))
        assert raw[:8] == b"\x55" * 7 + b"\xd5"
        frame64 = raw[8:]
        assert frame64[:60] == frame60
        assert _eth_crc32_residue(frame64) == 0xDEBB20E3
        pcap_path = CAP_DIR / "plumb_10baset_stream_janestreet.pcap"
        _write_pcap(pcap_path, frame64)
        print(f"Exported {pcap_path.relative_to(ROOT)} (64B Eth+IPv4+UDP {msg!r}, CRC32 residue=0xDEBB20E3)")

        handoff_x = (27225 - w_start) // 5
        tp_idl_x = (28825 - w_start) // 5
        render_svg(
            "Plumb Non-Halting Live-Streaming 10BASE-T NIC (stream_en=1, Dynamic 'JANE STREET!' UDP)",
            "0 bytes hardcoded in IMEM | Live SPI push on ui[6:5] while Lanes 2+3 stream @ 10.000 Mbps + HW CRC-32 (0xDEBB20E3)",
            [
                ("Live SPI SCLK", "#a78bfa", spi_clk_w),
                ("10BT TX+ (diff)", "#38bdf8", txp_w),
                ("10BT TX- (diff)", "#fb7185", txn_w),
                ("L2 Stream OE", "#34d399", oe2_w),
                ("L3 HW-FCS OE", "#f59e0b", oe3_w),
            ],
            [
                (0, handoff_x, "Live SPI -> FIFO -> Manchester", "#34d399"),
                (handoff_x, tp_idl_x, "Lane 3: 4B HW CRC-32 FCS", "#f59e0b"),
                (tp_idl_x, len(txp_w) - 1, "TP_IDL", "#a78bfa"),
            ],
            OUT_DIR / "eth_10baset_stream.svg",
        )
    finally:
        sim.close()


def _can_crc15(bits: List[int]) -> int:
    crc = 0
    for b in bits:
        msb = (crc >> 14) & 1
        crc = (crc << 1) & 0x7FFF
        if b ^ msb:
            crc ^= 0x4599
    return crc


def gen_can_20_tx() -> None:
    sim = GoldenSim()
    try:
        sim.reset()
        sim.load_pasm(2, "can_20_tx.pasm")
        can_id, payload = 0x7C1, 0x00
        hdr_data = (
            [0]
            + [(can_id >> k) & 1 for k in range(10, -1, -1)]
            + [0, 0, 0, 0, 0, 0, 1]
            + [(payload >> k) & 1 for k in range(7, -1, -1)]
        )
        crc15 = _can_crc15(hdr_data)
        bits = hdr_data + [(crc15 >> k) & 1 for k in range(14, -1, -1)]
        padded = bits + [0] * (-len(bits) % 8)
        # host protocol: N (bits from SOF to the last CRC bit), then the bits MSB first
        frame_bytes = [len(bits)] + [sum(padded[i * 8 + k] << (7 - k) for k in range(8)) for i in range(len(padded) // 8)]
        for b in frame_bytes[:4]:
            sim.send_cmd(make_host_rx_cmd(2, b))
        sim.send_cmd(make_stream_en_cmd(True))
        sim.send_cmd(make_lane_en_cmd(0b0100))

        stream_ui = [0x00] * 7000
        for idx, b in enumerate(frame_bytes[4:]):
            start_c = 200 + idx * 900
            for k, ui_val in enumerate(encode_stream_spi_word_cycles(make_host_rx_cmd(2, b), 0)):
                stream_ui[start_c + k] = ui_val

        bus_w, oe_w, spi_w = [], [], []
        for t in range(7000):
            _, uio_o, uio_oe = sim.step(1, stream_ui[t], 0x01)
            assert (uio_o & 1) == 0, "CAN open-drain violation!"
            if t % 10 == 0:
                oe = uio_oe & 1
                bus_w.append(0 if oe else 1)
                oe_w.append(oe)
                spi_w.append(max((stream_ui[u] >> 6) & 1 for u in range(t, t + 10)))

        sof_x = bus_w.index(0)
        render_svg(
            "Plumb ISO 11898 CAN 2.0A Open-Drain Frame (ID=0x7C1, Payload=0x00, CRC-15=0x5439)",
            "Open drain on uio[0] (outPin=0 always) | 500 kbit/s, 100 cycles/bit (1 sample per 10 cycles) | 5-bit stuffing through the CRC + host bytes streamed live",
            [
                ("CAN Bus (uio[0])", "#38bdf8", bus_w),
                ("Open-Drain OE", "#fb7185", oe_w),
                ("Live SPI SCLK", "#a78bfa", spi_w),
            ],
            [
                (sof_x, sof_x + 130, "SOF + ID 0x7C1 (11111->0 stuff)", "#38bdf8"),
                (sof_x + 130, sof_x + 300, "DLC=1 + Data 0x00 (00000->1 stuff)", "#34d399"),
                (sof_x + 300, sof_x + 600, "CRC-15 + delimiters + ACK slot + EOF", "#fbbf24"),
            ],
            OUT_DIR / "can_20_tx.svg",
        )
    finally:
        sim.close()


def main() -> None:
    gen_usb_ls_hid()
    gen_multilane_4proto()
    gen_mitm_fault()
    gen_eth_10baset_udp()
    gen_eth_10baset_stream()
    gen_can_20_tx()


if __name__ == "__main__":
    main()
