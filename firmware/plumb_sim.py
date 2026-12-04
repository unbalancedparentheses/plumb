#!/usr/bin/env python3
"""
Plumb Interactive Simulator, Disassembler & ASCII Logic-Analyzer CLI (`plumb_sim.py`)

Compiles/assembles ANY Plumb `.pasm` or Concrete `.con` firmware file, disassembles
the resulting 16-bit machine words, runs the full `tt_um_plumb` chip on the compiled
Lean 4 golden model (`plumb-golden`), and prints a crisp ASCII waveform!

Usage:
  python3 firmware/plumb_sim.py firmware/programs/ws2812_tx.pasm --rx 0xA6 --cycles 520
  python3 firmware/plumb_sim.py firmware/concrete/uart_tx.con --rx 0x5C --cycles 110
"""

from __future__ import annotations
import argparse
import subprocess
import sys
from pathlib import Path
from typing import List

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "firmware"))
sys.path.insert(0, str(ROOT / "firmware" / "concrete"))

import plumb_asm
import concrete_to_plumb as c2p
from rp2350_loader import (
    encode_spi_word_cycles,
    make_host_rx_cmd,
    make_imem_cmd,
    make_lane_en_cmd,
    make_readback_lane_cmd,
)

GOLDEN_BIN = ROOT / ".lake" / "build" / "bin" / "plumb-golden"

OP_NAMES = {
    0x0: "NOP", 0x1: "LDI", 0x2: "ALU", 0x3: "ADDI",
    0x4: "SETPIN", 0x5: "SETOE", 0x6: "OUTBIT", 0x7: "INBIT",
    0x8: "WAITPIN", 0x9: "JMP", 0xA: "DJNZ", 0xB: "WAITR",
    0xC: "EVTOUT", 0xD: "WAITEVT", 0xE: "CODEC", 0xF: "HOST_IO",
}


CODEC_NAMES = {
    0x0: "RESET", 0x1: "POLY_LO", 0x2: "POLY_HI", 0x3: "MODE",
    0x4: "FEED", 0x5: "CRC_LO", 0x6: "CRC_HI",
    0x7: "NRZI_DEC", 0x8: "STUFF_BIT", 0x9: "CRC_RAW",
    0xA: "POLY_B2", 0xB: "POLY_B3", 0xC: "CRC_B2", 0xD: "CRC_B3",
    0xE: "RESET_32",
}


def disassemble_word(w: int) -> str:
    op = (w >> 12) & 0xF
    rd = (w >> 10) & 0x3
    rs = (w >> 8) & 0x3
    imm = w & 0xFF
    name = OP_NAMES[op]
    if op == 0x0:
        return f"NOP {imm}"
    if op == 0x1:
        return f"LDI r{rd}, 0x{imm:02x}"
    if op == 0x3:
        return f"ADDI r{rd}, 0x{imm:02x}"
    if op in (0x4, 0x5):
        return f"{name} val=0x{(imm >> 4) & 0xF:x}, mask=0x{imm & 0xF:x}"
    if op == 0xA:
        return f"DJNZ r{rd}, {imm & 0x3F}"
    if op == 0xE:
        sub = CODEC_NAMES.get(imm & 0xF, f"0x{imm & 0xF:x}")
        return f"CODEC_{sub} r{rd}"
    return f"{name} rd={rd}, rs={rs}, imm=0x{imm:02x}"


def render_ascii_wave(label: str, bits: List[int], width: int = 80) -> str:
    # Downsample slightly if longer than width, or slice into clean window
    step = max(1, (len(bits) + width - 1) // width)
    sampled = bits[::step][:width]
    top = "".join("‾" if b else " " for b in sampled)
    bot = "".join(" " if b else "_" for b in sampled)
    return f"{label:>10s} |{top}|\n{'':>10s} |{bot}|"


def main() -> None:
    ap = argparse.ArgumentParser(description="Plumb Lean 4 Golden Simulator & ASCII Logic Analyzer")
    ap.add_argument("program", type=Path, help="Path to .pasm or .con firmware")
    ap.add_argument("--lane", type=int, default=0, choices=[0, 1, 2, 3])
    ap.add_argument("--rx", type=lambda s: int(s, 0), default=0xA5, help="Initial HOST_RX payload byte")
    ap.add_argument("--cycles", type=int, default=120, help="Run cycles to capture")
    ap.add_argument("--disasm", action="store_true", help="Print disassembled IMEM")
    args = ap.parse_args()

    src = args.program.read_text()
    if args.program.suffix == ".con":
        _, words, meta = c2p.compile_concrete(src)
        print(f"Compiled Concrete `{meta['module']}::{meta['function']}` with({', '.join(meta['capabilities'])}) -> {len(words)}/64 words")
    else:
        words = plumb_asm.assemble(src)
        print(f"Assembled `{args.program.name}` -> {len(words)}/64 words")

    if args.disasm:
        for i, w in enumerate(words):
            print(f"  {i:02d}: 0x{w:04x}  {disassemble_word(w)}")

    if not GOLDEN_BIN.exists():
        raise SystemExit(f"Lean golden binary not found at {GOLDEN_BIN}. Run `make lean` first.")

    proc = subprocess.Popen(
        [str(GOLDEN_BIN)],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
        bufsize=1,
    )

    def step(rst_n: int, ui: int, uio: int):
        proc.stdin.write(f"{rst_n} {ui:02x} {uio:02x}\n")
        proc.stdin.flush()
        return tuple(int(x, 16) for x in proc.stdout.readline().split())

    def send_cmd(word: int):
        for ui in encode_spi_word_cycles(word):
            step(1, ui, 0)

    try:
        for _ in range(3):
            step(0, 0, 0)
        for addr, inst in enumerate(words):
            send_cmd(make_imem_cmd(args.lane, addr, inst))
        send_cmd(make_host_rx_cmd(args.lane, args.rx))
        send_cmd(make_lane_en_cmd(1 << args.lane))

        uo_hist, uio_hist, oe_hist = [], [], []
        for _ in range(args.cycles):
            uo, uio, oe = step(1, 0, 0)
            uo_hist.append(uo)
            uio_hist.append(uio)
            oe_hist.append(oe)

        send_cmd(make_readback_lane_cmd(args.lane))
        host_tx, _, _ = step(1, 0x80, 0)
    finally:
        proc.stdin.close()
        proc.wait(timeout=5)

    print(f"\nLean 4 Golden Waveform (lane={args.lane}, HOST_RX=0x{args.rx:02x}, HOST_TX=0x{host_tx:02x}, {args.cycles} cycles):")
    if args.lane < 2:
        bit0 = args.lane * 4
        print(render_ascii_wave(f"uo_out[{bit0}]", [(v >> bit0) & 1 for v in uo_hist]))
        print(render_ascii_wave(f"uo_out[{bit0+1}]", [(v >> (bit0 + 1)) & 1 for v in uo_hist]))
    else:
        bit0 = (args.lane - 2) * 4
        print(render_ascii_wave(f"uio[{bit0}]", [(v >> bit0) & 1 for v in uio_hist]))
        print(render_ascii_wave(f"uio_oe[{bit0}]", [(v >> bit0) & 1 for v in oe_hist]))
        print(render_ascii_wave(f"uio_oe[{bit0+1}]", [(v >> (bit0 + 1)) & 1 for v in oe_hist]))


if __name__ == "__main__":
    main()
