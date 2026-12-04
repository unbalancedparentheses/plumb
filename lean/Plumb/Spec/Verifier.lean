import Plumb.Spec.ISA

/-!
# On-chip load-time program checker (`Plumb.Spec.Verifier`)

Each lane has a small checker that watches the words the host writes into that lane's
instruction memory (SPI command `0x1`) and decides, one word per write, whether the program
loaded so far is **safe**:

* the words were written in order, `0, 1, 2, …` (a write to address 0 starts a new program);
* no word is a reserved encoding (`CODEC` command `0xF`, `WAITEVT` mode 3);
* every `JMP`/`DJNZ` target is inside the loaded program;
* the last loaded word is an unconditional `JMP`, so execution cannot fall off the end.

`ProgramSafe p` states these conditions on a word list; `checkProgram p` is the fold of the
per-word step `ckStep` over `p` (what the hardware computes, one word per write);
`Plumb.Proofs.Verifier.checkProgram_iff` proves `checkProgram p = true ↔ ProgramSafe p`, and
`Plumb.Proofs.Verifier.safe_pc_in_bounds` proves that a lane running a safe program keeps its
program counter inside the program and never fetches a reserved encoding, on every execution.

The checker state is 21 bits per lane:

| Field | Width | Bits | Meaning |
| --- | --: | --- | --- |
| `cnt` | 7 | `[6:0]` | words accepted in order (`0..64`) |
| `err` | 1 | `[7]` | sticky: an out-of-order write or a reserved encoding |
| `addr` | 6 | `[13:8]` | `err`: the offending address; else the address of the jump with the largest target |
| `maxTgt` | 6 | `[19:14]` | largest `JMP`/`DJNZ` target accepted so far (0 if none) |
| `lastJmp` | 1 | `[20]` | the last accepted word is an unconditional `JMP` |
-/

namespace Plumb.Spec

/-- The word is not a reserved encoding: `CODEC` command `0xF` and `WAITEVT` mode 3 are
    undefined in the ISA (docs/ISA.md). -/
def wordLegal (w : BitVec 16) : Bool :=
  !((BitVec.extractLsb' 12 4 w == Op.CODEC) && (BitVec.extractLsb' 0 4 w == 0xF#4)) &&
  !((BitVec.extractLsb' 12 4 w == Op.WAITEVT) && (BitVec.extractLsb' 10 2 w == 3#2))

/-- `JMP` (any condition) or `DJNZ`: the instructions that can set the PC to `imm[5:0]`. -/
def isJump (w : BitVec 16) : Bool :=
  (BitVec.extractLsb' 12 4 w == Op.JMP) || (BitVec.extractLsb' 12 4 w == Op.DJNZ)

/-- The target of a `JMP`/`DJNZ`: `imm[5:0]`. -/
def jumpTarget (w : BitVec 16) : BitVec 6 := BitVec.extractLsb' 0 6 w

/-- Unconditional `JMP` (condition `rd = 0`): never falls through to `pc + 1`. -/
def isJmpAlways (w : BitVec 16) : Bool :=
  (BitVec.extractLsb' 12 4 w == Op.JMP) && (BitVec.extractLsb' 10 2 w == 0#2)

/-- Checker state of one lane (21 bits, see the module doc). -/
structure CkState where
  cnt     : BitVec 7 := 0#7
  err     : BitVec 1 := 0#1
  addr    : BitVec 6 := 0#6
  maxTgt  : BitVec 6 := 0#6
  lastJmp : BitVec 1 := 0#1
  deriving Repr, BEq, DecidableEq

def packCk (c : CkState) : BitVec 21 := c.lastJmp ++ c.maxTgt ++ c.addr ++ c.err ++ c.cnt

def unpackCk (v : BitVec 21) : CkState :=
  { cnt     := BitVec.extractLsb' 0 7 v
  , err     := BitVec.extractLsb' 7 1 v
  , addr    := BitVec.extractLsb' 8 6 v
  , maxTgt  := BitVec.extractLsb' 14 6 v
  , lastJmp := BitVec.extractLsb' 20 1 v }

/-- **One checker step**: the host writes word `w` to address `a` of this lane. A write to
    address 0 starts a new program. A write anywhere else must be the next address in order
    (`a = cnt`); an out-of-order write or a reserved encoding sets the sticky `err` and records
    `a`. Otherwise the word is accepted: `cnt` grows by one, `maxTgt` and its address track the
    largest jump target, and `lastJmp` records whether this word is an unconditional `JMP`. -/
def ckStep (st : CkState) (a : BitVec 6) (w : BitVec 16) : CkState :=
  let b : CkState := if a == 0#6 then {} else st
  if b.err == 1#1 then b
  else if !(((0#1 ++ a) == b.cnt) && wordLegal w) then { b with err := 1#1, addr := a }
  else
    let bigger := isJump w && BitVec.ult b.maxTgt (jumpTarget w)
    { cnt     := b.cnt + 1#7
      err     := 0#1
      addr    := if bigger then a else b.addr
      maxTgt  := if bigger then jumpTarget w else b.maxTgt
      lastJmp := if isJmpAlways w then 1#1 else 0#1 }

/-- **The `verified` bit**: no error, the last word is an unconditional `JMP`, and every jump
    target is below the number of words loaded. -/
def ckVerified (st : CkState) : Bool :=
  (st.err == 0#1) && (st.lastJmp == 1#1) && BitVec.ult (0#1 ++ st.maxTgt) st.cnt

/-- May the lane be enabled (host command `0x2`)? With the debug override off, only if its
    program is verified and its PC is inside the program. -/
def ckAllow (st : CkState) (pc : BitVec 6) (bypass : Bool) : Bool :=
  bypass || (ckVerified st && BitVec.ult (0#1 ++ pc) st.cnt)

/-- The address the readback reports: the last address of the program if verified, else the
    offending word: the out-of-order or reserved word (`err`), the jump whose target is past the
    end (`lastJmp`), or the last word, which falls through (neither). -/
def ckReportAddr (st : CkState) : BitVec 6 :=
  if !ckVerified st && ((st.err == 1#1) || (st.lastJmp == 1#1)) then st.addr
  else BitVec.extractLsb' 0 6 (st.cnt - 1#7)

/-- The status byte read back in configuration mode after `0x7` with `w[2] = 1`:
    `{verified, override, address[5:0]}`. -/
def ckStatus (st : CkState) (bypass : Bool) : BitVec 8 :=
  (if ckVerified st then 1#1 else 0#1) ++ ((if bypass then 1#1 else 0#1) ++ ckReportAddr st)

/-- Feed the words of `p` to the checker at addresses `a, a+1, …`. -/
def ckFeed (st : CkState) (a : Nat) : List (BitVec 16) → CkState
  | [] => st
  | w :: ws => ckFeed (ckStep st (BitVec.ofNat 6 a) w) (a + 1) ws

/-- **`checkProgram`**: the checker's verdict on program `p` loaded at addresses `0, 1, …`. -/
def checkProgram (p : List (BitVec 16)) : Bool :=
  decide (p.length ≤ 64) && ckVerified (ckFeed {} 0 p)

/-- **The safety property** the checker decides. -/
def ProgramSafe (p : List (BitVec 16)) : Prop :=
  0 < p.length ∧ p.length ≤ 64 ∧
  (∀ i (h : i < p.length), wordLegal p[i] = true) ∧
  (∀ i (h : i < p.length), isJump p[i] = true → (jumpTarget p[i]).toNat < p.length) ∧
  isJmpAlways (p.getLast?.getD 0#16) = true

/-! ### Bit-packed versions (what the RTL computes) -/

/-- Next packed state of the written lane. -/
def ckStepBits (v : BitVec 21) (a : BitVec 6) (w : BitVec 16) : BitVec 21 :=
  packCk (ckStep (unpackCk v) a w)

def ckAllowBits (v : BitVec 21) (pc : BitVec 6) (bypass : Bool) : Bool :=
  ckAllow (unpackCk v) pc bypass

def ckStatusBits (v : BitVec 21) (bypass : Bool) : BitVec 8 :=
  ckStatus (unpackCk v) bypass

end Plumb.Spec
