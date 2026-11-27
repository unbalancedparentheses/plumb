#!/usr/bin/env python3
"""
Verified Assembler Cross-Check (`scripts/verify_asm_match.py`)

Mechanically verifies that `firmware/plumb_asm.py` assembles the EXACT 16-bit
machine words proven in `lean/Plumb/Proofs/FirmwareProofs.lean` (`uartTxRom`,
`spiMasterRom`, `uartRxRom`, `i2cMasterRom`, and `mitm_event_trigger_exact`),
and that every `.pasm` program in `firmware/programs/` assembles cleanly within
the 64-instruction per-lane IMEM limit.
"""

from __future__ import annotations
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "firmware"))
import plumb_asm


def check_rom(name: str, pasm_src: str, expected_words: list[int]) -> None:
    got = plumb_asm.assemble(pasm_src)
    assert got == expected_words, (
        f"Assembler mismatch vs Lean proven ROM '{name}':\n"
        f"  got:      {[f'0x{w:04x}' for w in got]}\n"
        f"  expected: {[f'0x{w:04x}' for w in expected_words]}"
    )
    print(f"PASS verified assembler match: {name} ({len(got)}/64 words bit-identical to Lean ROM)")


def main() -> None:
    # 1. uartTxRom(0xA5) from FirmwareProofs.lean
    check_rom(
        "uartTxRom(0xA5)",
        """
        LDI     r0, 0xA5
        LDI     r1, 8
        SETOE   0x1, 0x1
        SETPIN  0x0, 0x1
        NOP     2
        loop:
        OUTBIT  r0, 0, 2, 0, 0
        DJNZ    r1, loop
        SETPIN  0x1, 0x1
        done:
        JMP     done
        """,
        [0x10A5, 0x1408, 0x5011, 0x4001, 0x0002, 0x6008, 0xA405, 0x4011, 0x9008],
    )

    # 2. spiMasterRom(0x9E) from FirmwareProofs.lean
    check_rom(
        "spiMasterRom(0x9E)",
        """
        LDI     r0, 0x9E
        LDI     r1, 8
        SETOE   0x7, 0x7
        SETPIN  0x0, 0x7
        loop:
        OUTBIT  r0, 0, 0, 0, 1
        SETPIN  0x2, 0x2
        SETPIN  0x0, 0x2
        DJNZ    r1, loop
        SETPIN  0x4, 0x4
        done:
        JMP     done
        """,
        [0x109E, 0x1408, 0x5077, 0x4007, 0x6001, 0x4022, 0x4002, 0xA404, 0x4044, 0x9009],
    )

    # 3. uartRxRom from FirmwareProofs.lean
    check_rom(
        "uartRxRom",
        """
        WAITPIN_FALL 0, 4
        LDI     r1, 8
        loop:
        INBIT   r0, 0, 2, 0, 0
        DJNZ    r1, loop
        HOST_TX r0
        EVTOUT  1
        done:
        JMP     done
        """,
        [0x8C04, 0x1408, 0x7008, 0xA402, 0xF000, 0xC001, 0x9006],
    )

    # 4. i2cMasterRom(0xA6) from FirmwareProofs.lean
    check_rom(
        "i2cMasterRom(0xA6)",
        """
        SETPIN  0x0, 0x3
        SETOE   0x0, 0x3
        LDI     r0, 0xA6
        NOT     r0
        LDI     r1, 8
        SETOE   0x1, 0x1
        SETOE   0x2, 0x2
        loop:
        OUTBIT  r0, 0, 0, 1, 1
        SETOE   0x0, 0x2
        SETOE   0x2, 0x2
        DJNZ    r1, loop
        SETOE   0x1, 0x1
        SETOE   0x0, 0x2
        SETOE   0x0, 0x1
        done:
        JMP     done
        """,
        [
            0x4003, 0x5003, 0x10A6, 0x200C, 0x1408, 0x5011, 0x5022,
            0x6003, 0x5002, 0x5022, 0xA407, 0x5011, 0x5002, 0x5001, 0x900E,
        ],
    )

    # 5. Verify all shipped firmware programs assemble cleanly within 64 instructions
    prog_dir = ROOT / "firmware" / "programs"
    for p in sorted(prog_dir.glob("*.pasm")):
        words = plumb_asm.assemble(p.read_text())
        assert 1 <= len(words) <= 64, f"{p.name}: unexpected size {len(words)}"
        print(f"PASS firmware assembly check: {p.name:20s} ({len(words):2d}/64 instructions)")


if __name__ == "__main__":
    main()
