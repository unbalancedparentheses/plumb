/-!
# Plumb ISA v1 Formal Specification (`Plumb.Spec.ISA`)

Single source of truth for Plumb's 16-bit cycle-exact protocol lane ISA.
All LambdaHDL RTL modules, Lean refinement proofs, firmware proofs, and
Verilator/cocotb lockstep tests prove or check equivalence against this file.
-/

namespace Plumb.Spec

-- 4-bit primary opcodes (`inst[15:12]`).
namespace Op
def NOP      : BitVec 4 := 0x0#4
def LDI      : BitVec 4 := 0x1#4
def ALU      : BitVec 4 := 0x2#4
def ADDI     : BitVec 4 := 0x3#4
def SETPIN   : BitVec 4 := 0x4#4
def SETOE    : BitVec 4 := 0x5#4
def OUTBIT   : BitVec 4 := 0x6#4
def INBIT    : BitVec 4 := 0x7#4
def WAITPIN  : BitVec 4 := 0x8#4
def JMP      : BitVec 4 := 0x9#4
def DJNZ     : BitVec 4 := 0xA#4
def WAITR    : BitVec 4 := 0xB#4
def EVTOUT   : BitVec 4 := 0xC#4
def WAITEVT  : BitVec 4 := 0xD#4
def CODEC    : BitVec 4 := 0xE#4
def HOST_IO  : BitVec 4 := 0xF#4
end Op

-- 4-bit ALU sub-opcodes (`inst[3:0]` when `op == Op.ALU`).
namespace AluSub
def MOV   : BitVec 4 := 0x0#4
def ADD   : BitVec 4 := 0x1#4
def SUB   : BitVec 4 := 0x2#4
def AND   : BitVec 4 := 0x3#4
def OR    : BitVec 4 := 0x4#4
def XOR   : BitVec 4 := 0x5#4
def INC   : BitVec 4 := 0x6#4
def DEC   : BitVec 4 := 0x7#4
def SHL   : BitVec 4 := 0x8#4
def SHR   : BitVec 4 := 0x9#4
def SHLC  : BitVec 4 := 0xA#4
def SHRC  : BitVec 4 := 0xB#4
def NOT   : BitVec 4 := 0xC#4
def CMPEQ : BitVec 4 := 0xD#4
def CMPLT : BitVec 4 := 0xE#4
def SETC  : BitVec 4 := 0xF#4
end AluSub

-- 4-bit Shared Codec commands (`inst[3:0]` when `op == Op.CODEC`).
namespace CodecCmd
def RESET     : BitVec 4 := 0x0#4
def POLY_LO   : BitVec 4 := 0x1#4
def POLY_HI   : BitVec 4 := 0x2#4
def MODE      : BitVec 4 := 0x3#4
def FEED      : BitVec 4 := 0x4#4
def CRC_LO    : BitVec 4 := 0x5#4
def CRC_HI    : BitVec 4 := 0x6#4
def NRZI_DEC  : BitVec 4 := 0x7#4
def STUFF_BIT : BitVec 4 := 0x8#4
def CRC_RAW   : BitVec 4 := 0x9#4
def POLY_B2   : BitVec 4 := 0xA#4
def POLY_B3   : BitVec 4 := 0xB#4
def CRC_B2    : BitVec 4 := 0xC#4
def CRC_B3    : BitVec 4 := 0xD#4
def RESET_32  : BitVec 4 := 0xE#4
end CodecCmd

/-- Complete 72-bit architectural state of one Plumb protocol lane. -/
structure LaneState where
  pc        : BitVec 6 := 0#6
  r0        : BitVec 8 := 0#8
  r1        : BitVec 8 := 0#8
  r2        : BitVec 8 := 0#8
  r3        : BitVec 8 := 0#8
  outPin    : BitVec 4 := 0#4
  outOe     : BitVec 4 := 0#4
  delay     : BitVec 8 := 0#8
  evtOut    : BitVec 4 := 0#4
  prevInPin : BitVec 4 := 0#4
  carry     : BitVec 1 := 0#1
  hostTx    : BitVec 8 := 0#8
  hostTxVld : BitVec 1 := 0#1
  deriving Repr, BEq, DecidableEq

/-- Pack `LaneState` into a canonical 72-bit vector matching LambdaHDL's state register. -/
def packLane (s : LaneState) : BitVec 72 :=
  s.hostTxVld ++ s.hostTx ++ s.carry ++ s.prevInPin ++ s.evtOut ++ s.delay ++
  s.outOe ++ s.outPin ++ s.r3 ++ s.r2 ++ s.r1 ++ s.r0 ++ s.pc

/-- Unpack a 72-bit vector into `LaneState`. -/
def unpackLane (v : BitVec 72) : LaneState :=
  { pc        := BitVec.extractLsb' 0  6 v
  , r0        := BitVec.extractLsb' 6  8 v
  , r1        := BitVec.extractLsb' 14 8 v
  , r2        := BitVec.extractLsb' 22 8 v
  , r3        := BitVec.extractLsb' 30 8 v
  , outPin    := BitVec.extractLsb' 38 4 v
  , outOe     := BitVec.extractLsb' 42 4 v
  , delay     := BitVec.extractLsb' 46 8 v
  , evtOut    := BitVec.extractLsb' 54 4 v
  , prevInPin := BitVec.extractLsb' 58 4 v
  , carry     := BitVec.extractLsb' 62 1 v
  , hostTx    := BitVec.extractLsb' 63 8 v
  , hostTxVld := BitVec.extractLsb' 71 1 v
  }

/-- Read register `idx ∈ 0..3`. -/
def getReg (s : LaneState) (idx : BitVec 2) : BitVec 8 :=
  if idx == 0#2 then s.r0
  else if idx == 1#2 then s.r1
  else if idx == 2#2 then s.r2
  else s.r3

/-- Write register `idx ∈ 0..3`. -/
def setReg (s : LaneState) (idx : BitVec 2) (v : BitVec 8) : LaneState :=
  { s with
    r0 := if idx == 0#2 then v else s.r0
    r1 := if idx == 1#2 then v else s.r1
    r2 := if idx == 2#2 then v else s.r2
    r3 := if idx == 3#2 then v else s.r3
  }

/-- Extract 1 bit from a 4-bit vector at index `idx ∈ 0..3`. -/
def getBit4 (v : BitVec 4) (idx : BitVec 2) : BitVec 1 :=
  if idx == 0#2 then BitVec.extractLsb' 0 1 v
  else if idx == 1#2 then BitVec.extractLsb' 1 1 v
  else if idx == 2#2 then BitVec.extractLsb' 2 1 v
  else BitVec.extractLsb' 3 1 v

/-- Update 1 bit in a 4-bit vector at index `idx ∈ 0..3`. -/
def setBit4 (v : BitVec 4) (idx : BitVec 2) (b : BitVec 1) : BitVec 4 :=
  let b0 := if idx == 0#2 then b else BitVec.extractLsb' 0 1 v
  let b1 := if idx == 1#2 then b else BitVec.extractLsb' 1 1 v
  let b2 := if idx == 2#2 then b else BitVec.extractLsb' 2 1 v
  let b3 := if idx == 3#2 then b else BitVec.extractLsb' 3 1 v
  b3 ++ b2 ++ b1 ++ b0

/-- Combinational codec response fed into a lane on `Op.CODEC`. -/
structure CodecResp where
  outBit   : BitVec 1 := 0#1
  stuffReq : BitVec 1 := 0#1
  crcLo    : BitVec 8 := 0#8
  crcHi    : BitVec 8 := 0#8
  deriving Repr, BEq, DecidableEq

/-- Pack `CodecResp` into 18 bits: `{crcHi[7:0], crcLo[7:0], stuffReq, outBit}`. -/
def packCodecResp (r : CodecResp) : BitVec 18 :=
  r.crcHi ++ r.crcLo ++ r.stuffReq ++ r.outBit

/-- Unpack 18-bit `CodecResp`. -/
def unpackCodecResp (v : BitVec 18) : CodecResp :=
  { outBit   := BitVec.extractLsb' 0  1 v
  , stuffReq := BitVec.extractLsb' 1  1 v
  , crcLo    := BitVec.extractLsb' 2  8 v
  , crcHi    := BitVec.extractLsb' 10 8 v
  }

/--
Pure cycle-exact single-lane transition function.
Inputs:
- `en`: lane enabled (`!cfg_mode && lane_en[i]`)
- `s`: current 72-bit `LaneState`
- `inst`: 16-bit instruction at `imem[s.pc]`
- `inPin`: current 4-bit lane input pins from Pin Crossbar
- `evtIn`: current 4-bit event bus from Event Crossbar
- `hostRx`: 8-bit host mailbox byte, `hostRxVld`: 1-bit valid
- `cresp`: combinational response from Shared Codec
-/
def stepLane
    (en : Bool)
    (s : LaneState)
    (inst : BitVec 16)
    (inPin : BitVec 4)
    (evtIn : BitVec 4)
    (hostRx : BitVec 8)
    (hostRxVld : BitVec 1)
    (cresp : CodecResp) : LaneState :=
  if !en then
    s
  else if s.delay != 0#8 then
    { s with
      delay     := s.delay - 1#8
      evtOut    := 0#4
      prevInPin := inPin
      hostTxVld := 0#1
    }
  else
    let op   := BitVec.extractLsb' 12 4 inst
    let rd   := BitVec.extractLsb' 10 2 inst
    let rs   := BitVec.extractLsb' 8  2 inst
    let imm  := BitVec.extractLsb' 0  8 inst
    let pc1  := s.pc + 1#6
    let vrd  := getReg s rd
    let vrs  := getReg s rs
    let base : LaneState :=
      { s with
        pc        := pc1
        evtOut    := 0#4
        prevInPin := inPin
        hostTxVld := 0#1
      }
    if op == Op.NOP then
      { base with delay := imm }
    else if op == Op.LDI then
      setReg base rd imm
    else if op == Op.ALU then
      let sub := BitVec.extractLsb' 0 4 imm
      let add9 := (0#1 ++ vrd) + (0#1 ++ vrs)
      let inc9 := (0#1 ++ vrd) + 1#9
      let res :=
        if sub == AluSub.MOV then vrs
        else if sub == AluSub.ADD then BitVec.extractLsb' 0 8 add9
        else if sub == AluSub.SUB then vrd - vrs
        else if sub == AluSub.AND then vrd &&& vrs
        else if sub == AluSub.OR  then vrd ||| vrs
        else if sub == AluSub.XOR then vrd ^^^ vrs
        else if sub == AluSub.INC then BitVec.extractLsb' 0 8 inc9
        else if sub == AluSub.DEC then vrd - 1#8
        else if sub == AluSub.SHL then (BitVec.extractLsb' 0 7 vrd) ++ 0#1
        else if sub == AluSub.SHR then 0#1 ++ (BitVec.extractLsb' 1 7 vrd)
        else if sub == AluSub.SHLC then (BitVec.extractLsb' 0 7 vrd) ++ s.carry
        else if sub == AluSub.SHRC then s.carry ++ (BitVec.extractLsb' 1 7 vrd)
        else if sub == AluSub.NOT then ~~~vrd
        else vrd
      let newCarry :=
        if sub == AluSub.ADD then BitVec.extractLsb' 8 1 add9
        else if sub == AluSub.SUB then if BitVec.ult vrd vrs then 1#1 else 0#1
        else if sub == AluSub.INC then BitVec.extractLsb' 8 1 inc9
        else if sub == AluSub.DEC then if vrd == 0#8 then 1#1 else 0#1
        else if sub == AluSub.SHL then BitVec.extractLsb' 7 1 vrd
        else if sub == AluSub.SHR then BitVec.extractLsb' 0 1 vrd
        else if sub == AluSub.SHLC then BitVec.extractLsb' 7 1 vrd
        else if sub == AluSub.SHRC then BitVec.extractLsb' 0 1 vrd
        else if sub == AluSub.CMPEQ then if vrd == vrs then 1#1 else 0#1
        else if sub == AluSub.CMPLT then if BitVec.ult vrd vrs then 1#1 else 0#1
        else if sub == AluSub.SETC then BitVec.extractLsb' 4 1 imm
        else s.carry
      let base' := { base with carry := newCarry }
      setReg base' rd res
    else if op == Op.ADDI then
      let add9 := (0#1 ++ vrd) + (0#1 ++ imm)
      let base' := { base with carry := BitVec.extractLsb' 8 1 add9 }
      setReg base' rd (BitVec.extractLsb' 0 8 add9)
    else if op == Op.SETPIN then
      let val4  := BitVec.extractLsb' 4 4 imm
      let mask4 := BitVec.extractLsb' 0 4 imm
      { base with outPin := (s.outPin &&& (~~~mask4)) ||| (val4 &&& mask4) }
    else if op == Op.SETOE then
      let oe4   := BitVec.extractLsb' 4 4 imm
      let mask4 := BitVec.extractLsb' 0 4 imm
      { base with outOe := (s.outOe &&& (~~~mask4)) ||| (oe4 &&& mask4) }
    else if op == Op.OUTBIT then
      let msb   := BitVec.extractLsb' 0 1 imm
      let oeSel := BitVec.extractLsb' 1 1 imm
      let dly   := 0#2 ++ BitVec.extractLsb' 2 6 imm
      let b     := if msb == 1#1 then BitVec.extractLsb' 7 1 vrd else BitVec.extractLsb' 0 1 vrd
      let sh    := if msb == 1#1 then (BitVec.extractLsb' 0 7 vrd) ++ 0#1 else 0#1 ++ (BitVec.extractLsb' 1 7 vrd)
      let base' :=
        { base with
          outPin := if oeSel == 1#1 then s.outPin else setBit4 s.outPin rs b
          outOe  := if oeSel == 1#1 then setBit4 s.outOe rs b else s.outOe
          delay  := dly
          carry  := b
        }
      setReg base' rd sh
    else if op == Op.INBIT then
      let msb  := BitVec.extractLsb' 0 1 imm
      let peek := BitVec.extractLsb' 1 1 imm
      let dly  := 0#2 ++ BitVec.extractLsb' 2 6 imm
      let b    := getBit4 inPin rs
      let sh   := if msb == 1#1 then (BitVec.extractLsb' 0 7 vrd) ++ b else b ++ (BitVec.extractLsb' 1 7 vrd)
      let nextV := if peek == 1#1 then vrd else sh
      let base' := { base with delay := dly, carry := b }
      setReg base' rd nextV
    else if op == Op.WAITPIN then
      let cur  := getBit4 inPin rs
      let prev := getBit4 s.prevInPin rs
      let met  :=
        if rd == 0#2 then cur == 0#1
        else if rd == 1#2 then cur == 1#1
        else if rd == 2#2 then (prev == 0#1) && (cur == 1#1)
        else (prev == 1#1) && (cur == 0#1)
      if met then
        { base with delay := imm }
      else
        { base with pc := s.pc }
    else if op == Op.JMP then
      let target := BitVec.extractLsb' 0 6 imm
      let taken :=
        if rd == 0#2 then true
        else if rd == 1#2 then vrs != 0#8
        else if rd == 2#2 then vrs == 0#8
        else s.carry == 1#1
      { base with pc := if taken then target else pc1 }
    else if op == Op.DJNZ then
      let target := BitVec.extractLsb' 0 6 imm
      let decV   := vrd - 1#8
      let base'  := { base with pc := if decV != 0#8 then target else pc1 }
      setReg base' rd decV
    else if op == Op.WAITR then
      { base with delay := vrd }
    else if op == Op.EVTOUT then
      { base with evtOut := BitVec.extractLsb' 0 4 imm }
    else if op == Op.WAITEVT then
      let mask4 := BitVec.extractLsb' 0 4 imm
      let hit   := (evtIn &&& mask4) != 0#4
      if rd == 0#2 then
        if hit then base else { base with pc := s.pc }
      else if rd == 1#2 then
        { base with carry := if hit then 1#1 else 0#1 }
      else
        { base with r3 := 0#4 ++ evtIn }
    else if op == Op.CODEC then
      let cmd := BitVec.extractLsb' 0 4 imm
      if cmd == CodecCmd.FEED then
        { base with
          carry := cresp.outBit
          r3    := (BitVec.extractLsb' 1 7 s.r3) ++ cresp.stuffReq
        }
      else if (cmd == CodecCmd.CRC_LO) || (cmd == CodecCmd.CRC_B2) then
        setReg base rd cresp.crcLo
      else if (cmd == CodecCmd.CRC_HI) || (cmd == CodecCmd.CRC_B3) then
        setReg base rd cresp.crcHi
      else if (cmd == CodecCmd.NRZI_DEC) || (cmd == CodecCmd.STUFF_BIT) || (cmd == CodecCmd.CRC_RAW) then
        { base with carry := cresp.outBit }
      else
        base
    else -- Op.HOST_IO
      if rs == 0#2 then
        { base with hostTx := vrd, hostTxVld := 1#1 }
      else if rs == 1#2 then
        let base' := { base with carry := hostRxVld }
        setReg base' rd hostRx
      else if rs == 2#2 then
        setReg base rd (0#4 ++ inPin)
      else
        { base with
          outPin := BitVec.extractLsb' 0 4 vrd
          outOe  := BitVec.extractLsb' 4 4 vrd
        }

/-- Bit-packed version of `stepLane` operating directly on `BitVec 72` and `BitVec 18`. -/
def stepLaneBits
    (en : Bool)
    (stateBits : BitVec 72)
    (inst : BitVec 16)
    (inPin : BitVec 4)
    (evtIn : BitVec 4)
    (hostRx : BitVec 8)
    (hostRxVld : BitVec 1)
    (crespBits : BitVec 18) : BitVec 72 :=
  packLane (stepLane en (unpackLane stateBits) inst inPin evtIn hostRx hostRxVld (unpackCodecResp crespBits))

/-- Helper: extract codec request from a lane's current state + instruction. -/
def laneCodecReq (en : Bool) (s : LaneState) (inst : BitVec 16) : Bool × BitVec 4 × BitVec 8 × BitVec 1 :=
  let op  := BitVec.extractLsb' 12 4 inst
  let rd  := BitVec.extractLsb' 10 2 inst
  let cmd := BitVec.extractLsb' 0  4 inst
  let active := en && (s.delay == 0#8) && (op == Op.CODEC)
  (active, cmd, getReg s rd, s.carry)

-- Instruction encoding helpers for readable Lean assembly & proofs.
namespace Encode
def mk (op : BitVec 4) (rd rs : BitVec 2) (imm : BitVec 8) : BitVec 16 :=
  op ++ rd ++ rs ++ imm

def nop (dly : BitVec 8 := 0#8) : BitVec 16 := mk Op.NOP 0#2 0#2 dly
def ldi (rd : BitVec 2) (imm : BitVec 8) : BitVec 16 := mk Op.LDI rd 0#2 imm
def alu (sub : BitVec 4) (rd rs : BitVec 2) (extra : BitVec 4 := 0#4) : BitVec 16 :=
  mk Op.ALU rd rs (extra ++ sub)
def addi (rd : BitVec 2) (imm : BitVec 8) : BitVec 16 := mk Op.ADDI rd 0#2 imm
def setpin (val4 mask4 : BitVec 4) : BitVec 16 := mk Op.SETPIN 0#2 0#2 (val4 ++ mask4)
def setoe (oe4 mask4 : BitVec 4) : BitVec 16 := mk Op.SETOE 0#2 0#2 (oe4 ++ mask4)
def outbit (rd pin : BitVec 2) (dly : BitVec 6 := 0#6) (oeSel : BitVec 1 := 0#1) (msb : BitVec 1 := 0#1) : BitVec 16 :=
  mk Op.OUTBIT rd pin (dly ++ oeSel ++ msb)
def inbit (rd pin : BitVec 2) (dly : BitVec 6 := 0#6) (peek : BitVec 1 := 0#1) (msb : BitVec 1 := 0#1) : BitVec 16 :=
  mk Op.INBIT rd pin (dly ++ peek ++ msb)
def waitpin (cond pin : BitVec 2) (dly : BitVec 8 := 0#8) : BitVec 16 := mk Op.WAITPIN cond pin dly
def jmp (cond reg : BitVec 2) (target : BitVec 6) : BitVec 16 := mk Op.JMP cond reg (0#2 ++ target)
def djnz (rd : BitVec 2) (target : BitVec 6) : BitVec 16 := mk Op.DJNZ rd 0#2 (0#2 ++ target)
def waitr (rd : BitVec 2) : BitVec 16 := mk Op.WAITR rd 0#2 0#8
def evtout (mask4 : BitVec 4) : BitVec 16 := mk Op.EVTOUT 0#2 0#2 (0#4 ++ mask4)
def waitevt (mode : BitVec 2) (mask4 : BitVec 4) : BitVec 16 := mk Op.WAITEVT mode 0#2 (0#4 ++ mask4)
def codec (cmd : BitVec 4) (rd : BitVec 2 := 0#2) : BitVec 16 := mk Op.CODEC rd 0#2 (0#4 ++ cmd)
def hostio (sub rd : BitVec 2) : BitVec 16 := mk Op.HOST_IO rd sub 0#8
end Encode

end Plumb.Spec
