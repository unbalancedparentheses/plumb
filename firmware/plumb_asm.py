#!/usr/bin/env python3
"""
Plumb ISA v1 Assembler & Disassembler (`plumb_asm.py`)

Assembles human-readable `.pasm` protocol firmware into 16-bit Plumb machine words
(max 64 instructions per lane) and optionally emits 32-bit RP2350 SPI loader frames.

Usage:
    python3 firmware/plumb_asm.py firmware/programs/uart_tx.pasm --lane 0 --format hex
"""

from __future__ import annotations
import argparse
import json
import re
import sys
from pathlib import Path
from typing import Dict, List, Tuple

OP = {
    "NOP": 0x0, "DELAY": 0x0,
    "LDI": 0x1,
    "ALU": 0x2,
    "ADDI": 0x3,
    "SETPIN": 0x4,
    "SETOE": 0x5,
    "OUTBIT": 0x6,
    "INBIT": 0x7,
    "WAITPIN": 0x8,
    "JMP": 0x9,
    "DJNZ": 0xA,
    "WAITR": 0xB,
    "EVTOUT": 0xC,
    "WAITEVT": 0xD,
    "CODEC": 0xE,
    "HOST_IO": 0xF,
}

ALU_SUB = {
    "MOV": 0x0, "ADD": 0x1, "SUB": 0x2, "AND": 0x3,
    "OR": 0x4,  "XOR": 0x5, "INC": 0x6, "DEC": 0x7,
    "SHL": 0x8, "SHR": 0x9, "SHLC": 0xA, "SHRC": 0xB,
    "NOT": 0xC, "CMPEQ": 0xD, "CMPLT": 0xE, "SETC": 0xF,
}

CODEC_CMD = {
    "RESET": 0x0, "POLY_LO": 0x1, "POLY_HI": 0x2, "MODE": 0x3,
    "FEED": 0x4, "CRC_LO": 0x5, "CRC_HI": 0x6,
    "NRZI_DEC": 0x7, "STUFF_BIT": 0x8, "CRC_RAW": 0x9,
    "POLY_B2": 0xA, "POLY_B3": 0xB, "CRC_B2": 0xC, "CRC_B3": 0xD,
    "RESET_32": 0xE,
}

REGS = {"R0": 0, "R1": 1, "R2": 2, "R3": 3}

def enc(op: int, rd: int = 0, rs: int = 0, imm: int = 0) -> int:
    assert 0 <= op <= 0xF, f"op out of range: {op}"
    assert 0 <= rd <= 0x3, f"rd out of range: {rd}"
    assert 0 <= rs <= 0x3, f"rs out of range: {rs}"
    assert 0 <= imm <= 0xFF, f"imm out of range: {imm}"
    return ((op & 0xF) << 12) | ((rd & 0x3) << 10) | ((rs & 0x3) << 8) | (imm & 0xFF)

def parse_reg(tok: str) -> int:
    u = tok.strip().upper()
    if u not in REGS:
        raise ValueError(f"Expected register r0..r3, got '{tok}'")
    return REGS[u]

def parse_int(tok: str, syms: Dict[str, int]) -> int:
    t = tok.strip()
    if t in syms:
        return syms[t]
    if t.upper() in syms:
        return syms[t.upper()]
    return int(t, 0)

def split_args(s: str) -> List[str]:
    if not s.strip():
        return []
    return [p.strip() for p in s.split(",") if p.strip()]

def assemble(source: str) -> List[int]:
    lines = source.splitlines()
    syms: Dict[str, int] = {}
    raw_insts: List[Tuple[int, str, List[str]]] = []

    # Pass 1: collect .equ constants, labels, and instructions
    pc = 0
    for lineno, raw in enumerate(lines, 1):
        line = raw.split(";", 1)[0].split("//", 1)[0].strip()
        if not line:
            continue
        # .equ NAME VALUE
        if line.lower().startswith(".equ"):
            parts = line.split(None, 2)
            if len(parts) != 3:
                raise ValueError(f"Line {lineno}: invalid .equ syntax: {raw}")
            name, val_s = parts[1].strip(), parts[2].strip()
            syms[name] = parse_int(val_s, syms)
            continue
        # Label(s)
        while ":" in line:
            lbl, rest = line.split(":", 1)
            lbl = lbl.strip()
            if not re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", lbl):
                raise ValueError(f"Line {lineno}: invalid label '{lbl}'")
            syms[lbl] = pc
            line = rest.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        mnem = parts[0].upper()
        args = split_args(parts[1]) if len(parts) > 1 else []
        raw_insts.append((lineno, mnem, args))
        pc += 1
        if pc > 64:
            raise ValueError(f"Line {lineno}: program exceeds 64-instruction lane IMEM limit")

    # Pass 2: encode each instruction
    words: List[int] = []
    for lineno, mnem, args in raw_insts:
        try:
            w = encode_one(mnem, args, syms)
        except Exception as e:
            raise ValueError(f"Line {lineno} ({mnem} {', '.join(args)}): {e}") from e
        words.append(w)
    return words

def encode_one(mnem: str, args: List[str], syms: Dict[str, int]) -> int:
    if mnem in ("NOP", "DELAY"):
        dly = parse_int(args[0], syms) if args else 0
        return enc(OP["NOP"], 0, 0, dly)
    if mnem == "LDI":
        return enc(OP["LDI"], parse_reg(args[0]), 0, parse_int(args[1], syms))
    if mnem == "ADDI":
        return enc(OP["ADDI"], parse_reg(args[0]), 0, parse_int(args[1], syms))
    if mnem in ALU_SUB:
        sub = ALU_SUB[mnem]
        if mnem in ("INC", "DEC", "SHL", "SHR", "SHLC", "SHRC", "NOT"):
            return enc(OP["ALU"], parse_reg(args[0]), 0, sub)
        if mnem == "SETC":
            bit = parse_int(args[0], syms) & 1
            return enc(OP["ALU"], 0, 0, (bit << 4) | sub)
        return enc(OP["ALU"], parse_reg(args[0]), parse_reg(args[1]), sub)
    if mnem == "SETPIN":
        val4 = parse_int(args[0], syms) & 0xF
        mask4 = parse_int(args[1], syms) & 0xF
        return enc(OP["SETPIN"], 0, 0, (val4 << 4) | mask4)
    if mnem == "SETOE":
        oe4 = parse_int(args[0], syms) & 0xF
        mask4 = parse_int(args[1], syms) & 0xF
        return enc(OP["SETOE"], 0, 0, (oe4 << 4) | mask4)
    if mnem == "OUTBIT":
        # OUTBIT rd, pin [, dly [, oeSel [, msb]]]
        rd = parse_reg(args[0])
        pin = parse_int(args[1], syms) & 3
        dly = parse_int(args[2], syms) & 0x3F if len(args) > 2 else 0
        oe_sel = parse_int(args[3], syms) & 1 if len(args) > 3 else 0
        msb = parse_int(args[4], syms) & 1 if len(args) > 4 else 0
        return enc(OP["OUTBIT"], rd, pin, (dly << 2) | (oe_sel << 1) | msb)
    if mnem == "INBIT":
        # INBIT rd, pin [, dly [, peek [, msb]]]
        rd = parse_reg(args[0])
        pin = parse_int(args[1], syms) & 3
        dly = parse_int(args[2], syms) & 0x3F if len(args) > 2 else 0
        peek = parse_int(args[3], syms) & 1 if len(args) > 3 else 0
        msb = parse_int(args[4], syms) & 1 if len(args) > 4 else 0
        return enc(OP["INBIT"], rd, pin, (dly << 2) | (peek << 1) | msb)
    if mnem.startswith("WAITPIN"):
        cond_map = {"WAITPIN_LO": 0, "WAITPIN_HI": 1, "WAITPIN_RISE": 2, "WAITPIN_FALL": 3}
        if mnem in cond_map:
            cond = cond_map[mnem]
            pin = parse_int(args[0], syms) & 3
            dly = parse_int(args[1], syms) & 0xFF if len(args) > 1 else 0
        else:
            cond = parse_int(args[0], syms) & 3
            pin = parse_int(args[1], syms) & 3
            dly = parse_int(args[2], syms) & 0xFF if len(args) > 2 else 0
        return enc(OP["WAITPIN"], cond, pin, dly)
    if mnem == "JMP":
        return enc(OP["JMP"], 0, 0, parse_int(args[0], syms) & 0x3F)
    if mnem == "JNZ":
        return enc(OP["JMP"], 1, parse_reg(args[0]), parse_int(args[1], syms) & 0x3F)
    if mnem == "JZ":
        return enc(OP["JMP"], 2, parse_reg(args[0]), parse_int(args[1], syms) & 0x3F)
    if mnem == "JC":
        return enc(OP["JMP"], 3, 0, parse_int(args[0], syms) & 0x3F)
    if mnem == "DJNZ":
        return enc(OP["DJNZ"], parse_reg(args[0]), 0, parse_int(args[1], syms) & 0x3F)
    if mnem == "WAITR":
        return enc(OP["WAITR"], parse_reg(args[0]), 0, 0)
    if mnem == "EVTOUT":
        return enc(OP["EVTOUT"], 0, 0, parse_int(args[0], syms) & 0xF)
    if mnem == "WAITEVT":
        # WAITEVT mask4  (blocking wait) OR WAITEVT mode, mask4
        if len(args) == 1:
            return enc(OP["WAITEVT"], 0, 0, parse_int(args[0], syms) & 0xF)
        return enc(OP["WAITEVT"], parse_int(args[0], syms) & 3, 0, parse_int(args[1], syms) & 0xF)
    if mnem == "POLLEVT":
        return enc(OP["WAITEVT"], 1, 0, parse_int(args[0], syms) & 0xF)
    if mnem == "READEVT":
        return enc(OP["WAITEVT"], 2, 0, 0)
    if mnem.startswith("CODEC_"):
        sub_name = mnem[len("CODEC_"):]
        if sub_name not in CODEC_CMD:
            raise ValueError(f"Unknown codec op '{mnem}'")
        cmd = CODEC_CMD[sub_name]
        rd = parse_reg(args[0]) if args else 0
        return enc(OP["CODEC"], rd, 0, cmd)
    if mnem == "HOST_TX":
        return enc(OP["HOST_IO"], parse_reg(args[0]), 0, 0)
    if mnem == "HOST_RX":
        return enc(OP["HOST_IO"], parse_reg(args[0]), 1, 0)
    if mnem == "READ_PINS":
        return enc(OP["HOST_IO"], parse_reg(args[0]), 2, 0)
    if mnem == "WRITE_PINS":
        return enc(OP["HOST_IO"], parse_reg(args[0]), 3, 0)
    raise ValueError(f"Unknown mnemonic '{mnem}'")

def cmd_write_imem(lane: int, addr: int, inst: int) -> int:
    return (0x1 << 28) | ((lane & 3) << 24) | ((addr & 0x3F) << 16) | (inst & 0xFFFF)

def cmd_lane_en(mask: int) -> int:
    return (0x2 << 28) | (mask & 0xF)

def cmd_out_xbar(phys_out: int, log_src: int) -> int:
    return (0x3 << 28) | ((phys_out & 0xF) << 16) | (log_src & 0xF)

def cmd_in_xbar(log_in: int, phys_src: int) -> int:
    return (0x4 << 28) | ((log_in & 0xF) << 16) | (phys_src & 0xF)

def cmd_host_rx(lane: int, byte: int) -> int:
    return (0x5 << 28) | ((lane & 3) << 24) | (byte & 0xFF)

def cmd_soft_reset() -> int:
    return 0x6 << 28

def cmd_readback_lane(lane: int) -> int:
    return (0x7 << 28) | (lane & 3)

def main() -> None:
    ap = argparse.ArgumentParser(description="Plumb ISA v1 Assembler")
    ap.add_argument("input", type=Path, help="Input .pasm file")
    ap.add_argument("--lane", type=int, default=0, help="Target lane (0..3) for SPI frames")
    ap.add_argument("--format", choices=["hex", "json", "spi"], default="hex")
    args = ap.parse_args()

    words = assemble(args.input.read_text())
    if args.format == "hex":
        for i, w in enumerate(words):
            print(f"{i:02d}: {w:04x}")
    elif args.format == "json":
        print(json.dumps({"lane": args.lane, "words": [f"0x{w:04x}" for w in words]}, indent=2))
    elif args.format == "spi":
        frames = [cmd_write_imem(args.lane, i, w) for i, w in enumerate(words)]
        for f in frames:
            print(f"0x{f:08x}")

if __name__ == "__main__":
    main()
