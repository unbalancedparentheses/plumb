import Std.Tactic.BVDecide
import Plumb.Spec.ISA
import Plumb.Proofs.BitLemmas

/-!
# Certified Lean 4 Plumb Assembler & Bijective ISA Codec (`Plumb.Asm`)

Defines a strongly-typed algebraic AST (`Instr`) for all 16 Plumb ISA v1 opcodes,
an executable encoder `encode : Instr → BitVec 16`, a total decoder
`decode : BitVec 16 → Instr`, and machine-checked **bijection proofs** across all
**65,536** possible 16-bit instruction words (`0 sorryAx`):

1. `asm_decode_encode`: `decode (encode i) = i` for every well-typed `Instr`.
2. `asm_encode_decode`: `encode (decode w) = w` for ALL `w : BitVec 16` — proving
   Plumb ISA v1 has **zero undefined/illegal bit patterns** and **zero aliasing**!
-/

namespace Plumb.Asm

open Plumb.Spec

/-- Strongly-typed instruction AST covering all 16 Plumb ISA v1 opcodes and all 16 bits losslessly. -/
inductive Instr where
  | nop     (rd rs : BitVec 2) (dly : BitVec 8)
  | ldi     (rd rs : BitVec 2) (imm : BitVec 8)
  | alu     (rd rs : BitVec 2) (extra : BitVec 4) (sub : BitVec 4)
  | addi    (rd rs : BitVec 2) (imm : BitVec 8)
  | setpin  (rd rs : BitVec 2) (val4 mask4 : BitVec 4)
  | setoe   (rd rs : BitVec 2) (oe4 mask4 : BitVec 4)
  | outbit  (rd pin : BitVec 2) (dly : BitVec 6) (oeSel msb : BitVec 1)
  | inbit   (rd pin : BitVec 2) (dly : BitVec 6) (peek msb : BitVec 1)
  | waitpin (cond pin : BitVec 2) (dly : BitVec 8)
  | jmp     (cond rs : BitVec 2) (pad : BitVec 2) (target : BitVec 6)
  | djnz    (rd rs : BitVec 2) (pad : BitVec 2) (target : BitVec 6)
  | waitr   (rd rs : BitVec 2) (imm : BitVec 8)
  | evtout  (rd rs : BitVec 2) (pad mask4 : BitVec 4)
  | waitevt (mode rs : BitVec 2) (pad mask4 : BitVec 4)
  | codec   (rd rs : BitVec 2) (pad cmd : BitVec 4)
  | hostio  (rd sub : BitVec 2) (imm : BitVec 8)
  deriving Repr, BEq, DecidableEq

/-- Encode a typed `Instr` into its canonical 16-bit Plumb machine word. -/
def encode : Instr → BitVec 16
  | .nop     rd rs dly           => Op.NOP     ++ rd ++ rs ++ dly
  | .ldi     rd rs imm           => Op.LDI     ++ rd ++ rs ++ imm
  | .alu     rd rs extra sub     => Op.ALU     ++ rd ++ rs ++ extra ++ sub
  | .addi    rd rs imm           => Op.ADDI    ++ rd ++ rs ++ imm
  | .setpin  rd rs val4 mask4    => Op.SETPIN  ++ rd ++ rs ++ val4 ++ mask4
  | .setoe   rd rs oe4 mask4     => Op.SETOE   ++ rd ++ rs ++ oe4 ++ mask4
  | .outbit  rd pin dly oe msb   => Op.OUTBIT  ++ rd ++ pin ++ dly ++ oe ++ msb
  | .inbit   rd pin dly pk msb   => Op.INBIT   ++ rd ++ pin ++ dly ++ pk ++ msb
  | .waitpin cond pin dly        => Op.WAITPIN ++ cond ++ pin ++ dly
  | .jmp     cond rs pad tgt     => Op.JMP     ++ cond ++ rs ++ pad ++ tgt
  | .djnz    rd rs pad tgt       => Op.DJNZ    ++ rd ++ rs ++ pad ++ tgt
  | .waitr   rd rs imm           => Op.WAITR   ++ rd ++ rs ++ imm
  | .evtout  rd rs pad mask4     => Op.EVTOUT  ++ rd ++ rs ++ pad ++ mask4
  | .waitevt mode rs pad mask4   => Op.WAITEVT ++ mode ++ rs ++ pad ++ mask4
  | .codec   rd rs pad cmd       => Op.CODEC   ++ rd ++ rs ++ pad ++ cmd
  | .hostio  rd sub imm          => Op.HOST_IO ++ rd ++ sub ++ imm

/-- Decode ANY 16-bit machine word into its unique typed `Instr`. -/
def decode (w : BitVec 16) : Instr :=
  let op   := BitVec.extractLsb' 12 4 w
  let rd   := BitVec.extractLsb' 10 2 w
  let rs   := BitVec.extractLsb' 8  2 w
  let imm  := BitVec.extractLsb' 0  8 w
  let hi4  := BitVec.extractLsb' 4  4 w
  let lo4  := BitVec.extractLsb' 0  4 w
  let dly6 := BitVec.extractLsb' 2  6 w
  let b1   := BitVec.extractLsb' 1  1 w
  let b0   := BitVec.extractLsb' 0  1 w
  let pad2 := BitVec.extractLsb' 6  2 w
  let tgt6 := BitVec.extractLsb' 0  6 w
  match op.toNat with
  | 0  => .nop rd rs imm
  | 1  => .ldi rd rs imm
  | 2  => .alu rd rs hi4 lo4
  | 3  => .addi rd rs imm
  | 4  => .setpin rd rs hi4 lo4
  | 5  => .setoe rd rs hi4 lo4
  | 6  => .outbit rd rs dly6 b1 b0
  | 7  => .inbit rd rs dly6 b1 b0
  | 8  => .waitpin rd rs imm
  | 9  => .jmp rd rs pad2 tgt6
  | 10 => .djnz rd rs pad2 tgt6
  | 11 => .waitr rd rs imm
  | 12 => .evtout rd rs hi4 lo4
  | 13 => .waitevt rd rs hi4 lo4
  | 14 => .codec rd rs hi4 lo4
  | _  => .hostio rd rs imm

/-- Assemble a list of typed `Instr`s into a 64-word Lane IMEM ROM function. -/
def assembleRom (prog : List Instr) (pc : BitVec 6) : BitVec 16 :=
  match prog[pc.toNat]? with
  | some i => encode i
  | none   => 0#16

private theorem ext_op_8 (op : BitVec 4) (a b : BitVec 2) (c : BitVec 8) :
    BitVec.extractLsb' 12 4 (op ++ a ++ b ++ c) = op := by plumb_bv_bits_all

private theorem ext_op_44 (op : BitVec 4) (a b : BitVec 2) (c d : BitVec 4) :
    BitVec.extractLsb' 12 4 (op ++ a ++ b ++ c ++ d) = op := by plumb_bv_bits_all

private theorem ext_op_611 (op : BitVec 4) (a b : BitVec 2) (c : BitVec 6) (d e : BitVec 1) :
    BitVec.extractLsb' 12 4 (op ++ a ++ b ++ c ++ d ++ e) = op := by plumb_bv_bits_all

private theorem ext_op_26 (op : BitVec 4) (a b c : BitVec 2) (d : BitVec 6) :
    BitVec.extractLsb' 12 4 (op ++ a ++ b ++ c ++ d) = op := by plumb_bv_bits_all

set_option linter.unusedSimpArgs false in
/-- **Certified Assembler Left-Inverse Theorem (`asm_decode_encode`):**
    Decoding an encoded instruction recovers the EXACT original `Instr` with zero field loss
    or opcode aliasing across all 16 opcodes! -/
theorem asm_decode_encode (i : Instr) : decode (encode i) = i := by
  cases i <;>
    (simp only [encode, decode, ext_op_8, ext_op_44, ext_op_611, ext_op_26,
                Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE,
                Op.OUTBIT, Op.INBIT, Op.WAITPIN, Op.JMP, Op.DJNZ, Op.WAITR,
                Op.EVTOUT, Op.WAITEVT, Op.CODEC, Op.HOST_IO,
                BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
     congr 1 <;> plumb_bv_bits_all)

/-- **Certified ISA Total Bijection Theorem (`asm_encode_decode`):**
    For ALL 65,536 possible 16-bit machine words `w : BitVec 16`, decoding then re-encoding
    recovers the EXACT word `w` — proving zero undefined encodings and zero trap states! -/
theorem asm_encode_decode (w : BitVec 16) : encode (decode w) = w := by
  have hop : BitVec.extractLsb' 12 4 w = 0x0#4 ∨ BitVec.extractLsb' 12 4 w = 0x1#4 ∨
             BitVec.extractLsb' 12 4 w = 0x2#4 ∨ BitVec.extractLsb' 12 4 w = 0x3#4 ∨
             BitVec.extractLsb' 12 4 w = 0x4#4 ∨ BitVec.extractLsb' 12 4 w = 0x5#4 ∨
             BitVec.extractLsb' 12 4 w = 0x6#4 ∨ BitVec.extractLsb' 12 4 w = 0x7#4 ∨
             BitVec.extractLsb' 12 4 w = 0x8#4 ∨ BitVec.extractLsb' 12 4 w = 0x9#4 ∨
             BitVec.extractLsb' 12 4 w = 0xA#4 ∨ BitVec.extractLsb' 12 4 w = 0xB#4 ∨
             BitVec.extractLsb' 12 4 w = 0xC#4 ∨ BitVec.extractLsb' 12 4 w = 0xD#4 ∨
             BitVec.extractLsb' 12 4 w = 0xE#4 ∨ BitVec.extractLsb' 12 4 w = 0xF#4 :=
    Plumb.Proofs.BitLemmas.bv4_cases _
  rcases hop with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (unfold decode
     simp only [h, BitVec.toNat_ofNat]
     unfold encode Op.NOP Op.LDI Op.ALU Op.ADDI Op.SETPIN Op.SETOE Op.OUTBIT Op.INBIT
            Op.WAITPIN Op.JMP Op.DJNZ Op.WAITR Op.EVTOUT Op.WAITEVT Op.CODEC Op.HOST_IO
     plumb_bv_bits_all)

end Plumb.Asm
