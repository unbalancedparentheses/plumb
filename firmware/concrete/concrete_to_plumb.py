#!/usr/bin/env python3
"""
Concrete -> Plumb ISA v1 Prototype Compiler (`concrete_to_plumb.py`)

Compiles capability-checked Concrete hardware-protocol firmware (`.con`)
into cycle-exact Plumb assembly (`.pasm`) and 16-bit Plumb machine words.

Supported Concrete protocol subset:
  - `mod <Name> { ... }`
  - `const NAME: u8 = VALUE;`
  - `#[requires(...)]`, `#[ensures(...)]`, `#[cycle_budget(...)]`
  - `pub fn entry() with(Pins, Timing, HostIO, Events, Codec) { ... }`
    * Enforces capability checks at compile time!
  - `let mut x: u8 = <imm>;` (allocates hardware registers r0..r3)
  - `x = ~x;` / `x = x + imm;` / `x = x ^ y;`
  - `loop { ... }`
  - `for i in 0..N { ... }` (lowers to `LDI` + `DJNZ`)
  - `if host::rx(x) { ... }` (lowers to `HOST_RX` + `JC`)
  - Hardware intrinsics:
      pins::set_oe(val, mask), pins::set(val, mask),
      pins::out_bit_lsb(reg, pin, dly), pins::out_bit_msb(reg, pin, dly),
      pins::out_oe_msb(reg, pin, dly), pins::in_bit_lsb(reg, pin, dly),
      pins::in_bit_msb(reg, pin, dly), pins::wait_fall(pin, dly), pins::wait_hi(pin, dly),
      timing::delay(cycles),
      host::tx(reg),
      events::emit(mask), events::wait(mask)

Usage:
  python3 firmware/concrete/concrete_to_plumb.py firmware/concrete/uart_tx.con --emit pasm
  python3 firmware/concrete/concrete_to_plumb.py firmware/concrete/uart_tx.con --emit hex
"""

from __future__ import annotations
import argparse
import re
import sys
from pathlib import Path
from typing import Dict, List, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "firmware"))
import plumb_asm


class CompileError(Exception):
    pass


CAP_REQUIREMENTS = {
    "pins": "Pins",
    "timing": "Timing",
    "host": "HostIO",
    "events": "Events",
    "codec": "Codec",
}


def strip_comments(src: str) -> str:
    out_lines = []
    for line in src.splitlines():
        out_lines.append(line.split("//", 1)[0])
    return "\n".join(out_lines)


def split_args(arg_str: str) -> List[str]:
    if not arg_str.strip():
        return []
    return [a.strip() for a in arg_str.split(",") if a.strip()]


class PlumbCodegen:
    def __init__(self, caps: Set[str], consts: Dict[str, int]):
        self.caps = caps
        self.consts = consts
        self.reg_map: Dict[str, str] = {}
        self.used_regs: Set[str] = set()
        self.out: List[str] = []
        self.lbl_id = 0

    def fresh_label(self, prefix: str) -> str:
        self.lbl_id += 1
        return f"L_{prefix}_{self.lbl_id}"

    def require_cap(self, ns: str, stmt: str) -> None:
        need = CAP_REQUIREMENTS.get(ns)
        if need and need not in self.caps:
            raise CompileError(
                f"Capability violation in `{stmt}`: requires `with({need})`, "
                f"but function only declares `with({', '.join(sorted(self.caps))})`"
            )

    def alloc_reg(self, var: str) -> str:
        if var in self.reg_map:
            return self.reg_map[var]
        for r in ("r0", "r1", "r2", "r3"):
            if r not in self.used_regs:
                self.used_regs.add(r)
                self.reg_map[var] = r
                return r
        raise CompileError(
            f"Register allocation overflow for `{var}`: Plumb lane has 4 architectural registers (r0..r3)"
        )

    def get_reg(self, var: str) -> str:
        if var in self.reg_map:
            return self.reg_map[var]
        raise CompileError(f"Undeclared variable `{var}`")

    def eval_int(self, expr: str) -> int:
        tok = expr.strip()
        if tok in self.consts:
            return self.consts[tok]
        return int(tok, 0)

    def emit(self, line: str) -> None:
        self.out.append(line)

    def compile_block(self, body: str) -> None:
        i = 0
        n = len(body)
        while i < n:
            while i < n and body[i] in " \t\r\n;":
                i += 1
            if i >= n:
                break

            # `loop { ... }`
            m = re.match(r"loop\s*\{", body[i:])
            if m:
                inner, end_i = extract_braced(body, i + m.end() - 1)
                lbl = self.fresh_label("loop")
                self.emit(f"{lbl}:")
                self.compile_block(inner)
                self.emit(f"        JMP     {lbl}")
                i = end_i
                continue

            # `for <var> in 0..<N> { ... }`
            m = re.match(r"for\s+([A-Za-z_]\w*)\s+in\s+0\.\.([A-Za-z0-9_]+)\s*\{", body[i:])
            if m:
                var, count_tok = m.group(1), m.group(2)
                count = self.eval_int(count_tok)
                inner, end_i = extract_braced(body, i + m.end() - 1)
                reg = self.alloc_reg(var)
                lbl = self.fresh_label(f"for_{var}")
                self.emit(f"        LDI     {reg}, {count}")
                self.emit(f"{lbl}:")
                self.compile_block(inner)
                self.emit(f"        DJNZ    {reg}, {lbl}")
                i = end_i
                continue

            # `if shl_msb(<var>) { ... } else { ... }` (shifts MSB into carry and branches!)
            m = re.match(r"if\s+shl_msb\(\s*([A-Za-z_]\w*)\s*\)\s*\{", body[i:])
            if m:
                var = m.group(1)
                reg = self.get_reg(var)
                then_body, after_then = extract_braced(body, i + m.end() - 1)
                m_else = re.match(r"\s*else\s*\{", body[after_then:])
                if not m_else:
                    raise CompileError("Expected `else { ... }` after `if shl_msb(...) { ... }`")
                else_body, end_i = extract_braced(body, after_then + m_else.end() - 1)
                lbl_one = self.fresh_label("msb_one")
                lbl_end = self.fresh_label("msb_end")
                self.emit(f"        SHL     {reg}")
                self.emit(f"        JC      {lbl_one}")
                self.compile_block(else_body)
                self.emit(f"        JMP     {lbl_end}")
                self.emit(f"{lbl_one}:")
                self.compile_block(then_body)
                self.emit(f"{lbl_end}:")
                i = end_i
                continue

            # `if host::rx(<var>) { ... }`
            m = re.match(r"if\s+host::rx\(\s*([A-Za-z_]\w*)\s*\)\s*\{", body[i:])
            if m:
                self.require_cap("host", m.group(0))
                var = m.group(1)
                reg = self.get_reg(var)
                inner, end_i = extract_braced(body, i + m.end() - 1)
                lbl_then = self.fresh_label("rx_ok")
                lbl_end = self.fresh_label("rx_skip")
                self.emit(f"        HOST_RX {reg}")
                self.emit(f"        JC      {lbl_then}")
                self.emit(f"        JMP     {lbl_end}")
                self.emit(f"{lbl_then}:")
                self.compile_block(inner)
                self.emit(f"{lbl_end}:")
                i = end_i
                continue

            # Statement terminated by `;`
            semi = body.find(";", i)
            if semi == -1:
                raise CompileError(f"Missing `;` near: {body[i:i+40]!r}")
            stmt = body[i:semi].strip()
            self.compile_stmt(stmt)
            i = semi + 1

    def compile_stmt(self, stmt: str) -> None:
        # `let mut x: u8 = <val>`
        m = re.match(r"let\s+(?:mut\s+)?([A-Za-z_]\w*)\s*:\s*u8\s*=\s*(.+)$", stmt)
        if m:
            var, rhs = m.group(1), m.group(2).strip()
            reg = self.alloc_reg(var)
            val = self.eval_int(rhs)
            self.emit(f"        LDI     {reg}, {val}")
            return

        # `x = ~x`
        m = re.match(r"([A-Za-z_]\w*)\s*=\s*~\s*([A-Za-z_]\w*)$", stmt)
        if m and m.group(1) == m.group(2):
            reg = self.get_reg(m.group(1))
            self.emit(f"        NOT     {reg}")
            return

        # `x = x + imm`
        m = re.match(r"([A-Za-z_]\w*)\s*=\s*([A-Za-z_]\w*)\s*\+\s*([A-Za-z0-9_]+)$", stmt)
        if m and m.group(1) == m.group(2):
            reg = self.get_reg(m.group(1))
            imm = self.eval_int(m.group(3))
            self.emit(f"        ADDI    {reg}, {imm}")
            return

        # Intrinsic call: `ns::fn(args...)`
        m = re.match(r"([A-Za-z_]\w*)::([A-Za-z_]\w*)\s*\((.*)\)$", stmt)
        if not m:
            raise CompileError(f"Unsupported Concrete statement: `{stmt}`")
        ns, fn, arg_s = m.group(1), m.group(2), m.group(3)
        self.require_cap(ns, stmt)
        args = split_args(arg_s)

        if ns == "pins":
            if fn == "set_oe":
                v, msk = self.eval_int(args[0]), self.eval_int(args[1])
                self.emit(f"        SETOE   0x{v:x}, 0x{msk:x}")
            elif fn == "set":
                v, msk = self.eval_int(args[0]), self.eval_int(args[1])
                self.emit(f"        SETPIN  0x{v:x}, 0x{msk:x}")
            elif fn == "out_bit_lsb":
                reg = self.get_reg(args[0])
                pin, dly = self.eval_int(args[1]), self.eval_int(args[2])
                self.emit(f"        OUTBIT  {reg}, {pin}, {dly}, 0, 0")
            elif fn == "out_bit_msb":
                reg = self.get_reg(args[0])
                pin, dly = self.eval_int(args[1]), self.eval_int(args[2])
                self.emit(f"        OUTBIT  {reg}, {pin}, {dly}, 0, 1")
            elif fn == "out_oe_msb":
                reg = self.get_reg(args[0])
                pin, dly = self.eval_int(args[1]), self.eval_int(args[2])
                self.emit(f"        OUTBIT  {reg}, {pin}, {dly}, 1, 1")
            elif fn == "in_bit_lsb":
                reg = self.get_reg(args[0])
                pin, dly = self.eval_int(args[1]), self.eval_int(args[2])
                self.emit(f"        INBIT   {reg}, {pin}, {dly}, 0, 0")
            elif fn == "in_bit_msb":
                reg = self.get_reg(args[0])
                pin, dly = self.eval_int(args[1]), self.eval_int(args[2])
                self.emit(f"        INBIT   {reg}, {pin}, {dly}, 0, 1")
            elif fn == "wait_fall":
                pin, dly = self.eval_int(args[0]), self.eval_int(args[1])
                self.emit(f"        WAITPIN_FALL {pin}, {dly}")
            elif fn == "wait_hi":
                pin, dly = self.eval_int(args[0]), self.eval_int(args[1])
                self.emit(f"        WAITPIN_HI {pin}, {dly}")
            else:
                raise CompileError(f"Unknown pins intrinsic `{fn}`")
        elif ns == "timing":
            if fn == "delay":
                cyc = self.eval_int(args[0])
                if cyc < 1:
                    raise CompileError("timing::delay(cycles) requires cycles >= 1")
                self.emit(f"        NOP     {cyc - 1}")
            else:
                raise CompileError(f"Unknown timing intrinsic `{fn}`")
        elif ns == "host":
            if fn == "tx":
                reg = self.get_reg(args[0])
                self.emit(f"        HOST_TX {reg}")
            else:
                raise CompileError(f"Unknown host intrinsic `{fn}`")
        elif ns == "events":
            if fn == "emit":
                msk = self.eval_int(args[0])
                self.emit(f"        EVTOUT  {msk}")
            elif fn == "wait":
                msk = self.eval_int(args[0])
                self.emit(f"        WAITEVT 0, {msk}")
            else:
                raise CompileError(f"Unknown events intrinsic `{fn}`")
        else:
            raise CompileError(f"Unknown hardware namespace `{ns}`")


def extract_braced(s: str, open_idx: int) -> Tuple[str, int]:
    assert s[open_idx] == "{"
    depth = 0
    for j in range(open_idx, len(s)):
        if s[j] == "{":
            depth += 1
        elif s[j] == "}":
            depth -= 1
            if depth == 0:
                return s[open_idx + 1 : j], j + 1
    raise CompileError("Unmatched `{` in Concrete source")


def compile_concrete(source: str) -> Tuple[str, List[int], dict]:
    clean = strip_comments(source)

    # Extract module body
    m_mod = re.search(r"mod\s+([A-Za-z_]\w*)\s*\{", clean)
    if not m_mod:
        raise CompileError("Expected `mod <Name> { ... }`")
    mod_name = m_mod.group(1)
    mod_body, _ = extract_braced(clean, m_mod.end() - 1)

    # Extract constants
    consts: Dict[str, int] = {}
    for cm in re.finditer(r"const\s+([A-Za-z_]\w*)\s*:\s*u8\s*=\s*([^;]+);", mod_body):
        consts[cm.group(1)] = int(cm.group(2).strip(), 0)

    # Extract contract annotations
    contracts = re.findall(r"#\[(requires|ensures|cycle_budget)\(([^)]+)\)\]", mod_body)

    # Extract `pub fn <name>() with(<caps>) { ... }`
    m_fn = re.search(
        r"pub\s+fn\s+([A-Za-z_]\w*)\s*\(\s*\)\s*with\s*\(([^)]*)\)\s*\{",
        mod_body,
    )
    if not m_fn:
        raise CompileError("Expected `pub fn <name>() with(<Caps>) { ... }`")
    fn_name = m_fn.group(1)
    caps = {c.strip() for c in m_fn.group(2).split(",") if c.strip()}
    fn_body, _ = extract_braced(mod_body, m_fn.end() - 1)

    cg = PlumbCodegen(caps, consts)
    cg.emit(f"; Compiled from Concrete module `{mod_name}::{fn_name}`")
    cg.emit(f"; Capabilities verified: with({', '.join(sorted(caps))})")
    for kind, expr in contracts:
        cg.emit(f"; Contract #[{kind}({expr})]")
    cg.compile_block(fn_body)

    pasm = "\n".join(cg.out) + "\n"
    words = plumb_asm.assemble(pasm)
    meta = {
        "module": mod_name,
        "function": fn_name,
        "capabilities": sorted(caps),
        "contracts": contracts,
        "registers": cg.reg_map,
        "instruction_count": len(words),
    }
    return pasm, words, meta


def main() -> None:
    ap = argparse.ArgumentParser(description="Concrete -> Plumb ISA v1 Prototype Compiler")
    ap.add_argument("input", type=Path, help="Input Concrete (.con) protocol file")
    ap.add_argument("--emit", choices=["pasm", "hex", "meta"], default="pasm")
    args = ap.parse_args()

    pasm, words, meta = compile_concrete(args.input.read_text())
    if args.emit == "pasm":
        print(pasm, end="")
    elif args.emit == "hex":
        for i, w in enumerate(words):
            print(f"{i:02d}: {w:04x}")
    elif args.emit == "meta":
        import json
        print(json.dumps(meta, indent=2))


if __name__ == "__main__":
    main()
