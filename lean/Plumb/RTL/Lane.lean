import LambdaHDL
import Plumb.Spec.ISA

/-!
# LambdaHDL Cycle-Exact Protocol Lane (`Plumb.RTL.Lane`)

Clean-sheet deeply-embedded `LambdaHDL` implementation of Plumb's 16-opcode
cycle-exact protocol processor:
- `laneStepExpr`: pure combinational 72-bit next-state `HExpr` across all 16 opcodes
- `plumbLaneStepMod` (`PlumbLaneStep`): instantiated 4× hierarchically inside `PlumbCore`!
- `plumbLaneMod` (`PlumbLane`): standalone sequential lane module (for Lean induction & Yosys SAT)
-/

namespace Plumb.RTL

open LambdaHDL HExpr
open Plumb.Spec

/-- Helper: pack all 13 lane state fields into the canonical 72-bit vector (left-associated to match `BitVec.append`). -/
def packLaneExpr
    (pc : HExpr (.bv 6))
    (r0 r1 r2 r3 : HExpr (.bv 8))
    (outPin outOe : HExpr (.bv 4))
    (delay : HExpr (.bv 8))
    (evtOut prevInPin : HExpr (.bv 4))
    (carry : HExpr (.bv 1))
    (hostTx : HExpr (.bv 8))
    (hostTxVld : HExpr (.bv 1)) : HExpr (.bv 72) :=
  bvCat (bvCat (bvCat (bvCat (bvCat (bvCat (bvCat (bvCat (bvCat (bvCat (bvCat (bvCat hostTxVld hostTx) carry) prevInPin) evtOut) delay) outOe) outPin) r3) r2) r1) r0) pc

/-- Helper: update 1 bit of a 4-bit vector at 2-bit index `idx` (left-associated to match `BitVec.append`). -/
def setBit4Expr (v : HExpr (.bv 4)) (idx : HExpr (.bv 2)) (b : HExpr (.bv 1)) : HExpr (.bv 4) :=
  let b0 := HExpr.mux (idx === .litBV 0#2) b (.bvSlice v 0 1)
  let b1 := HExpr.mux (idx === .litBV 1#2) b (.bvSlice v 1 1)
  let b2 := HExpr.mux (idx === .litBV 2#2) b (.bvSlice v 2 1)
  let b3 := HExpr.mux (idx === .litBV 3#2) b (.bvSlice v 3 1)
  bvCat (bvCat (bvCat b3 b2) b1) b0

/-- Helper: read 1 bit of a 4-bit vector at 2-bit index `idx`. -/
def getBit4Expr (v : HExpr (.bv 4)) (idx : HExpr (.bv 2)) : HExpr (.bv 1) :=
  mux4 idx (.bvSlice v 0 1) (.bvSlice v 1 1) (.bvSlice v 2 1) (.bvSlice v 3 1)

/-- Reference opcode select: a first-match comparison chain over the 16 per-opcode next states
    (the original `PlumbLaneStep` select; `opTree` is proved equal to it). -/
def opChain (op : HExpr (.bv 4)) : List (HExpr (.bv 72)) → HExpr (.bv 72)
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] =>
    priorityMux
      [ (op === .litBV Op.NOP,     x0)
      , (op === .litBV Op.LDI,     x1)
      , (op === .litBV Op.ALU,     x2)
      , (op === .litBV Op.ADDI,    x3)
      , (op === .litBV Op.SETPIN,  x4)
      , (op === .litBV Op.SETOE,   x5)
      , (op === .litBV Op.OUTBIT,  x6)
      , (op === .litBV Op.INBIT,   x7)
      , (op === .litBV Op.WAITPIN, x8)
      , (op === .litBV Op.JMP,     x9)
      , (op === .litBV Op.DJNZ,    x10)
      , (op === .litBV Op.WAITR,   x11)
      , (op === .litBV Op.EVTOUT,  x12)
      , (op === .litBV Op.WAITEVT, x13)
      , (op === .litBV Op.CODEC,   x14)
      ] x15
  | _ => .litBV 0#72

/-- Opcode select as a balanced tree of binary muxes on the four opcode bits
    (`HExpr.indexedMux`): entry `i` is the next state of opcode `i`. -/
def opTree (op : HExpr (.bv 4)) (xs : List (HExpr (.bv 72))) : HExpr (.bv 72) :=
  indexedMux op fun i => xs.getD i.toNat (.litBV 0#72)

/-- Combinational 72-bit lane next-state expression, parameterized by the opcode select. -/
def laneStepExprWith
    (opSel : HExpr (.bv 4) → List (HExpr (.bv 72)) → HExpr (.bv 72))
    (en        : HExpr .bit)
    (stateBits : HExpr (.bv 72))
    (inst      : HExpr (.bv 16))
    (inPin     : HExpr (.bv 4))
    (evtIn     : HExpr (.bv 4))
    (hostRx    : HExpr (.bv 8))
    (hostRxVld : HExpr (.bv 1))
    (crespBits : HExpr (.bv 18)) : HExpr (.bv 72) :=
  let pc        := HExpr.bvSlice stateBits 0  6
  let r0        := HExpr.bvSlice stateBits 6  8
  let r1        := HExpr.bvSlice stateBits 14 8
  let r2        := HExpr.bvSlice stateBits 22 8
  let r3        := HExpr.bvSlice stateBits 30 8
  let outPin    := HExpr.bvSlice stateBits 38 4
  let outOe     := HExpr.bvSlice stateBits 42 4
  let delay     := HExpr.bvSlice stateBits 46 8
  let prevInPin := HExpr.bvSlice stateBits 58 4
  let carry     := HExpr.bvSlice stateBits 62 1
  let hostTx    := HExpr.bvSlice stateBits 63 8

  let cOutBit   := HExpr.bvSlice crespBits 0  1
  let cStuffReq := HExpr.bvSlice crespBits 1  1
  let cCrcLo    := HExpr.bvSlice crespBits 2  8
  let cCrcHi    := HExpr.bvSlice crespBits 10 8

  let op   := HExpr.bvSlice inst 12 4
  let rd   := HExpr.bvSlice inst 10 2
  let rs   := HExpr.bvSlice inst 8  2
  let imm  := HExpr.bvSlice inst 0  8
  let pc1  := pc + .litBV 1#6

  let vrd := mux4 rd r0 r1 r2 r3
  let vrs := mux4 rs r0 r1 r2 r3

  let packWriteRd (pcN : HExpr (.bv 6)) (rdVal : HExpr (.bv 8))
      (opN oeN : HExpr (.bv 4)) (dlyN : HExpr (.bv 8)) (cyN : HExpr (.bv 1)) : HExpr (.bv 72) :=
    let r0' := HExpr.mux (rd === .litBV 0#2) rdVal r0
    let r1' := HExpr.mux (rd === .litBV 1#2) rdVal r1
    let r2' := HExpr.mux (rd === .litBV 2#2) rdVal r2
    let r3' := HExpr.mux (rd === .litBV 3#2) rdVal r3
    packLaneExpr pcN r0' r1' r2' r3' opN oeN dlyN (.litBV 0#4) inPin cyN hostTx (.litBV 0#1)

  let delayStall := packLaneExpr pc  r0 r1 r2 r3 outPin outOe (delay - .litBV 1#8) (.litBV 0#4) inPin carry hostTx (.litBV 0#1)
  let baseState  := packLaneExpr pc1 r0 r1 r2 r3 outPin outOe delay (.litBV 0#4) inPin carry hostTx (.litBV 0#1)

  -- 0x0: NOP / DELAY
  let stNop := packLaneExpr pc1 r0 r1 r2 r3 outPin outOe imm (.litBV 0#4) inPin carry hostTx (.litBV 0#1)
  -- 0x1: LDI
  let stLdi := packWriteRd pc1 imm outPin outOe delay carry

  -- 0x2: ALU
  let sub  := bvSlice imm 0 4
  let vrd9 := bvCat (litBV 0#1) vrd
  let vrs9 := bvCat (litBV 0#1) vrs
  let add9 := vrd9 + vrs9
  let sub9 := vrd9 - vrs9
  let inc9 := vrd9 + litBV 1#9
  let ultBit := bvSlice sub9 8 1

  let aluRes :=
    priorityMux
      [ (sub === litBV AluSub.MOV,  vrs)
      , (sub === litBV AluSub.ADD,  bvSlice add9 0 8)
      , (sub === litBV AluSub.SUB,  vrd - vrs)
      , (sub === litBV AluSub.AND,  vrd &&& vrs)
      , (sub === litBV AluSub.OR,   vrd ||| vrs)
      , (sub === litBV AluSub.XOR,  vrd ^^^ vrs)
      , (sub === litBV AluSub.INC,  bvSlice inc9 0 8)
      , (sub === litBV AluSub.DEC,  vrd - litBV 1#8)
      , (sub === litBV AluSub.SHL,  bvCat (bvSlice vrd 0 7) (litBV 0#1))
      , (sub === litBV AluSub.SHR,  bvCat (litBV 0#1) (bvSlice vrd 1 7))
      , (sub === litBV AluSub.SHLC, bvCat (bvSlice vrd 0 7) carry)
      , (sub === litBV AluSub.SHRC, bvCat carry (bvSlice vrd 1 7))
      , (sub === litBV AluSub.NOT,  ~~~vrd)
      ] vrd

  let aluCarry :=
    priorityMux
      [ (sub === litBV AluSub.ADD,   bvSlice add9 8 1)
      , (sub === litBV AluSub.SUB,   ultBit)
      , (sub === litBV AluSub.INC,   bvSlice inc9 8 1)
      , (sub === litBV AluSub.DEC,   HExpr.mux (vrd === litBV 0#8) (litBV 1#1) (litBV 0#1))
      , (sub === litBV AluSub.SHL,   bvSlice vrd 7 1)
      , (sub === litBV AluSub.SHR,   bvSlice vrd 0 1)
      , (sub === litBV AluSub.SHLC,  bvSlice vrd 7 1)
      , (sub === litBV AluSub.SHRC,  bvSlice vrd 0 1)
      , (sub === litBV AluSub.CMPEQ, HExpr.mux (vrd === vrs) (litBV 1#1) (litBV 0#1))
      , (sub === litBV AluSub.CMPLT, ultBit)
      , (sub === litBV AluSub.SETC,  bvSlice imm 4 1)
      ] carry

  let stAlu := packWriteRd pc1 aluRes outPin outOe delay aluCarry

  -- 0x3: ADDI
  let addi9  := vrd9 + bvCat (litBV 0#1) imm
  let stAddi := packWriteRd pc1 (bvSlice addi9 0 8) outPin outOe delay (bvSlice addi9 8 1)

  -- 0x4: SETPIN / 0x5: SETOE
  let hi4      := bvSlice imm 4 4
  let lo4      := bvSlice imm 0 4
  let stSetPin := packLaneExpr pc1 r0 r1 r2 r3 ((outPin &&& ~~~lo4) ||| (hi4 &&& lo4)) outOe delay (litBV 0#4) inPin carry hostTx (litBV 0#1)
  let stSetOe  := packLaneExpr pc1 r0 r1 r2 r3 outPin ((outOe  &&& ~~~lo4) ||| (hi4 &&& lo4)) delay (litBV 0#4) inPin carry hostTx (litBV 0#1)

  -- 0x6: OUTBIT
  let obMsb   := bvSlice imm 0 1 === litBV 1#1
  let obOeSel := bvSlice imm 1 1 === litBV 1#1
  let obDly   := bvCat (litBV 0#2) (bvSlice imm 2 6)
  let obBit   := HExpr.mux obMsb (bvSlice vrd 7 1) (bvSlice vrd 0 1)
  let obShift : HExpr (.bv 8) := HExpr.mux (t := .bv 8) obMsb (bvCat (bvSlice vrd 0 7) (litBV 0#1)) (bvCat (litBV 0#1) (bvSlice vrd 1 7))
  let obPinN  := HExpr.mux obOeSel outPin (setBit4Expr outPin rs obBit)
  let obOeN   := HExpr.mux obOeSel (setBit4Expr outOe rs obBit) outOe
  let stOutBit := packWriteRd pc1 obShift obPinN obOeN obDly obBit

  -- 0x7: INBIT
  let ibBit    := getBit4Expr inPin rs
  let ibShift : HExpr (.bv 8) := HExpr.mux (t := .bv 8) obMsb (bvCat (bvSlice vrd 0 7) ibBit) (bvCat ibBit (bvSlice vrd 1 7))
  let ibVal    := HExpr.mux obOeSel vrd ibShift
  let stInBit  := packWriteRd pc1 ibVal outPin outOe obDly ibBit

  -- 0x8: WAITPIN
  let wpCur   := getBit4Expr inPin rs
  let wpPrev  := getBit4Expr prevInPin rs
  let wpRise  := (wpPrev === litBV 0#1) &&& (wpCur === litBV 1#1)
  let wpFall  := (wpPrev === litBV 1#1) &&& (wpCur === litBV 0#1)
  let wpMet   := mux4 rd (wpCur === litBV 0#1) (wpCur === litBV 1#1) wpRise wpFall
  let stWaitPin := HExpr.mux wpMet
    (packLaneExpr pc1 r0 r1 r2 r3 outPin outOe imm   (litBV 0#4) inPin carry hostTx (litBV 0#1))
    (packLaneExpr pc  r0 r1 r2 r3 outPin outOe delay (litBV 0#4) inPin carry hostTx (litBV 0#1))

  -- 0x9: JMP
  let target   := bvSlice imm 0 6
  let jmpTaken := mux4 rd (litBit true) (~~~(vrs === litBV 0#8)) (vrs === litBV 0#8) (carry === litBV 1#1)
  let stJmp    := packLaneExpr (HExpr.mux jmpTaken target pc1) r0 r1 r2 r3 outPin outOe delay (litBV 0#4) inPin carry hostTx (litBV 0#1)

  -- 0xA: DJNZ
  let decV   := vrd - litBV 1#8
  let djPc   := HExpr.mux (decV === litBV 0#8) pc1 target
  let stDjnz := packWriteRd djPc decV outPin outOe delay carry

  -- 0xB: WAITR
  let stWaitR := packLaneExpr pc1 r0 r1 r2 r3 outPin outOe vrd (litBV 0#4) inPin carry hostTx (litBV 0#1)

  -- 0xC: EVTOUT
  let stEvtOut := packLaneExpr pc1 r0 r1 r2 r3 outPin outOe delay lo4 inPin carry hostTx (litBV 0#1)

  -- 0xD: WAITEVT
  let evtHit := ~~~((evtIn &&& lo4) === litBV 0#4)
  let stWaitEvt :=
    priorityMux
      [ (rd === litBV 0#2, HExpr.mux evtHit baseState
          (packLaneExpr pc r0 r1 r2 r3 outPin outOe delay (litBV 0#4) inPin carry hostTx (litBV 0#1)))
      , (rd === litBV 1#2,
          packLaneExpr pc1 r0 r1 r2 r3 outPin outOe delay (litBV 0#4) inPin
            (HExpr.mux evtHit (litBV 1#1) (litBV 0#1)) hostTx (litBV 0#1))
      ] (packLaneExpr pc1 r0 r1 r2 (bvCat (litBV 0#4) evtIn) outPin outOe delay (litBV 0#4) inPin carry hostTx (litBV 0#1))

  -- 0xE: CODEC
  let stCodecFeed := packLaneExpr pc1 r0 r1 r2 (bvCat (bvSlice r3 1 7) cStuffReq) outPin outOe delay (litBV 0#4) inPin cOutBit hostTx (litBV 0#1)
  let stCodecLo   := packWriteRd pc1 cCrcLo outPin outOe delay carry
  let stCodecHi   := packWriteRd pc1 cCrcHi outPin outOe delay carry
  let stCodecBit  := packLaneExpr pc1 r0 r1 r2 r3 outPin outOe delay (litBV 0#4) inPin cOutBit hostTx (litBV 0#1)
  let stCodec :=
    priorityMux
      [ (sub === litBV CodecCmd.FEED,      stCodecFeed)
      , (sub === litBV CodecCmd.CRC_LO,    stCodecLo)
      , (sub === litBV CodecCmd.CRC_B2,    stCodecLo)
      , (sub === litBV CodecCmd.CRC_HI,    stCodecHi)
      , (sub === litBV CodecCmd.CRC_B3,    stCodecHi)
      , (sub === litBV CodecCmd.NRZI_DEC,  stCodecBit)
      , (sub === litBV CodecCmd.STUFF_BIT, stCodecBit)
      , (sub === litBV CodecCmd.CRC_RAW,   stCodecBit)
      ] baseState

  -- 0xF: HOST_IO
  let stHost :=
    mux4 rs
      (packLaneExpr pc1 r0 r1 r2 r3 outPin outOe delay (litBV 0#4) inPin carry vrd (litBV 1#1))
      (packWriteRd pc1 hostRx outPin outOe delay hostRxVld)
      (packWriteRd pc1 (bvCat (litBV 0#4) inPin) outPin outOe delay carry)
      (packLaneExpr pc1 r0 r1 r2 r3 (bvSlice vrd 0 4) (bvSlice vrd 4 4) delay (litBV 0#4) inPin carry hostTx (litBV 0#1))

  let execState := opSel op
    [stNop, stLdi, stAlu, stAddi, stSetPin, stSetOe, stOutBit, stInBit,
     stWaitPin, stJmp, stDjnz, stWaitR, stEvtOut, stWaitEvt, stCodec, stHost]

  let activeState := HExpr.mux (delay === .litBV 0#8) execState delayStall
  HExpr.mux en activeState stateBits

/-- Combinational 72-bit lane next-state expression in `LambdaHDL` `HExpr` (tree opcode select;
    equal to `laneStepExprChain`, see `laneStepExpr_eq_chain`). -/
def laneStepExpr := laneStepExprWith opTree

/-- The original lane next-state expression, with the comparison-chain opcode select. -/
def laneStepExprChain := laneStepExprWith opChain

/-- Hierarchical combinational lane stepper (`PlumbLaneStep`, instantiated 4× in `PlumbCore`). -/
def plumbLaneStepMod : HModule :=
  let nextSt := laneStepExpr
    (bitRef "en") (bvRef 72 "state_in") (bvRef 16 "inst")
    (bvRef 4 "in_pin") (bvRef 4 "evt_in")
    (bvRef 8 "host_rx") (bvRef 1 "host_rx_vld") (bvRef 18 "cresp_bits")
  { name    := "PlumbLaneStep"
    inputs  :=
      [ { name := "en",          ty := .bit }
      , { name := "state_in",    ty := .bv 72 }
      , { name := "inst",        ty := .bv 16 }
      , { name := "in_pin",      ty := .bv 4 }
      , { name := "evt_in",      ty := .bv 4 }
      , { name := "host_rx",     ty := .bv 8 }
      , { name := "host_rx_vld", ty := .bv 1 }
      , { name := "cresp_bits",  ty := .bv 18 } ]
    outputs := [ { name := "next_state", ty := .bv 72, expr := nextSt } ] }

/-- Standalone sequential `PlumbLane` module (for Lean sequential induction & Yosys SAT). -/
def plumbLaneMod : HModule :=
  let nextSt := laneStepExpr
    (bitRef "en") (bvRef 72 "state") (bvRef 16 "inst")
    (bvRef 4 "in_pin") (bvRef 4 "evt_in")
    (bvRef 8 "host_rx") (bvRef 1 "host_rx_vld") (bvRef 18 "cresp_bits")
  { name    := "PlumbLane"
    inputs  :=
      [ { name := "soft_rst",    ty := .bit }
      , { name := "en",          ty := .bit }
      , { name := "inst",        ty := .bv 16 }
      , { name := "in_pin",      ty := .bv 4 }
      , { name := "evt_in",      ty := .bv 4 }
      , { name := "host_rx",     ty := .bv 8 }
      , { name := "host_rx_vld", ty := .bv 1 }
      , { name := "cresp_bits",  ty := .bv 18 } ]
    regs    := [ { name := "state", ty := .bv 72, init := 0#72 } ]
    rules   :=
      [ { name    := "rule_step"
          guard   := .litBit true
          updates :=
            [ .setReg "state" (.bv 72) (.mux (bitRef "soft_rst") (.litBV 0#72) nextSt) ] } ]
    outputs := [ { name := "out", ty := .bv 72, expr := bvRef 72 "state" } ] }

end Plumb.RTL
