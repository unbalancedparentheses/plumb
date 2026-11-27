import Sparkle
import Sparkle.Compiler.Elab
import Plumb.Spec.ISA

/-!
# Synthesizable Sparkle Protocol Lane (`Plumb.RTL.Lane`)

Implements the complete 16-bit cycle-exact Plumb protocol lane purely in Sparkle's
Signal-DSL. Proven 100% bit-exact against `Plumb.Spec.stepLaneBits` in
`Plumb.Proofs.LaneProofs` and emitted directly to SystemVerilog (`rtl/gen/plumb_lane.sv`).
-/

namespace Plumb.RTL

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Plumb.Spec

@[inline] def getRegSig {dom : DomainConfig}
    (r0 r1 r2 r3 : Signal dom (BitVec 8))
    (idx : Signal dom (BitVec 2)) : Signal dom (BitVec 8) :=
  hw_cond r3
    | (idx === (0#2 : BitVec 2)) => r0
    | (idx === (1#2 : BitVec 2)) => r1
    | (idx === (2#2 : BitVec 2)) => r2

@[inline] def getBit4Sig {dom : DomainConfig}
    (v : Signal dom (BitVec 4))
    (idx : Signal dom (BitVec 2)) : Signal dom (BitVec 1) :=
  hw_cond (v.map (BitVec.extractLsb' 3 1 ·))
    | (idx === (0#2 : BitVec 2)) => v.map (BitVec.extractLsb' 0 1 ·)
    | (idx === (1#2 : BitVec 2)) => v.map (BitVec.extractLsb' 1 1 ·)
    | (idx === (2#2 : BitVec 2)) => v.map (BitVec.extractLsb' 2 1 ·)

@[inline] def setBit4Sig {dom : DomainConfig}
    (v : Signal dom (BitVec 4))
    (idx : Signal dom (BitVec 2))
    (b : Signal dom (BitVec 1)) : Signal dom (BitVec 4) :=
  let b0 := Signal.mux (idx === (0#2 : BitVec 2)) b (v.map (BitVec.extractLsb' 0 1 ·))
  let b1 := Signal.mux (idx === (1#2 : BitVec 2)) b (v.map (BitVec.extractLsb' 1 1 ·))
  let b2 := Signal.mux (idx === (2#2 : BitVec 2)) b (v.map (BitVec.extractLsb' 2 1 ·))
  let b3 := Signal.mux (idx === (3#2 : BitVec 2)) b (v.map (BitVec.extractLsb' 3 1 ·))
  b3 ++ b2 ++ b1 ++ b0

@[inline] def packLaneSig {dom : DomainConfig}
    (pc : Signal dom (BitVec 6))
    (r0 r1 r2 r3 : Signal dom (BitVec 8))
    (outPin outOe : Signal dom (BitVec 4))
    (delay : Signal dom (BitVec 8))
    (evtOut prevInPin : Signal dom (BitVec 4))
    (carry : Signal dom (BitVec 1))
    (hostTx : Signal dom (BitVec 8))
    (hostTxVld : Signal dom (BitVec 1)) : Signal dom (BitVec 72) :=
  hostTxVld ++ hostTx ++ carry ++ prevInPin ++ evtOut ++ delay ++
  outOe ++ outPin ++ r3 ++ r2 ++ r1 ++ r0 ++ pc

@[inline] def packLaneWithReg {dom : DomainConfig}
    (pc : Signal dom (BitVec 6))
    (r0 r1 r2 r3 : Signal dom (BitVec 8))
    (rd : Signal dom (BitVec 2))
    (rdVal : Signal dom (BitVec 8))
    (outPin outOe : Signal dom (BitVec 4))
    (delay : Signal dom (BitVec 8))
    (evtOut prevInPin : Signal dom (BitVec 4))
    (carry : Signal dom (BitVec 1))
    (hostTx : Signal dom (BitVec 8))
    (hostTxVld : Signal dom (BitVec 1)) : Signal dom (BitVec 72) :=
  let nr0 := Signal.mux (rd === (0#2 : BitVec 2)) rdVal r0
  let nr1 := Signal.mux (rd === (1#2 : BitVec 2)) rdVal r1
  let nr2 := Signal.mux (rd === (2#2 : BitVec 2)) rdVal r2
  let nr3 := Signal.mux (rd === (3#2 : BitVec 2)) rdVal r3
  packLaneSig pc nr0 nr1 nr2 nr3 outPin outOe delay evtOut prevInPin carry hostTx hostTxVld

/-- Synthesizable single-cycle combinational transition of a Plumb protocol lane. -/
def laneStepSig {dom : DomainConfig}
    (en        : Signal dom Bool)
    (stateBits : Signal dom (BitVec 72))
    (inst      : Signal dom (BitVec 16))
    (inPin     : Signal dom (BitVec 4))
    (evtIn     : Signal dom (BitVec 4))
    (hostRx    : Signal dom (BitVec 8))
    (hostRxVld : Signal dom (BitVec 1))
    (crespBits : Signal dom (BitVec 18)) : Signal dom (BitVec 72) :=
  -- Unpack current 72-bit lane state
  let pc        := stateBits.map (BitVec.extractLsb' 0  6 ·)
  let r0        := stateBits.map (BitVec.extractLsb' 6  8 ·)
  let r1        := stateBits.map (BitVec.extractLsb' 14 8 ·)
  let r2        := stateBits.map (BitVec.extractLsb' 22 8 ·)
  let r3        := stateBits.map (BitVec.extractLsb' 30 8 ·)
  let outPin    := stateBits.map (BitVec.extractLsb' 38 4 ·)
  let outOe     := stateBits.map (BitVec.extractLsb' 42 4 ·)
  let delay     := stateBits.map (BitVec.extractLsb' 46 8 ·)
  let prevInPin := stateBits.map (BitVec.extractLsb' 58 4 ·)
  let carry     := stateBits.map (BitVec.extractLsb' 62 1 ·)
  let hostTx    := stateBits.map (BitVec.extractLsb' 63 8 ·)

  -- Unpack 18-bit codec response
  let cOutBit   := crespBits.map (BitVec.extractLsb' 0  1 ·)
  let cStuffReq := crespBits.map (BitVec.extractLsb' 1  1 ·)
  let cCrcLo    := crespBits.map (BitVec.extractLsb' 2  8 ·)
  let cCrcHi    := crespBits.map (BitVec.extractLsb' 10 8 ·)

  -- Decode 16-bit instruction
  let op   := inst.map (BitVec.extractLsb' 12 4 ·)
  let rd   := inst.map (BitVec.extractLsb' 10 2 ·)
  let rs   := inst.map (BitVec.extractLsb' 8  2 ·)
  let imm  := inst.map (BitVec.extractLsb' 0  8 ·)
  let pc1  := pc + (1#6 : BitVec 6)
  let vrd  := getRegSig r0 r1 r2 r3 rd
  let vrs  := getRegSig r0 r1 r2 r3 rs

  let zEvt : Signal dom (BitVec 4) := Signal.lit dom 0#4
  let zVld : Signal dom (BitVec 1) := Signal.lit dom 0#1

  -- Stall state when delay != 0
  let delayStall :=
    packLaneSig pc r0 r1 r2 r3 outPin outOe (delay - (1#8 : BitVec 8)) zEvt inPin carry hostTx zVld

  -- Base state (pc+1, evtOut=0, prevInPin=inPin, hostTxVld=0)
  let baseState :=
    packLaneSig pc1 r0 r1 r2 r3 outPin outOe delay zEvt inPin carry hostTx zVld

  -- Op.NOP / DELAY
  let stNop :=
    packLaneSig pc1 r0 r1 r2 r3 outPin outOe imm zEvt inPin carry hostTx zVld

  -- Op.LDI
  let stLdi :=
    packLaneWithReg pc1 r0 r1 r2 r3 rd imm outPin outOe delay zEvt inPin carry hostTx zVld

  -- Op.ALU
  let sub  := imm.map (BitVec.extractLsb' 0 4 ·)
  let vrd9 : Signal dom (BitVec 9) := (0#1 : BitVec 1) ++ vrd
  let vrs9 : Signal dom (BitVec 9) := (0#1 : BitVec 1) ++ vrs
  let add9 := vrd9 + vrs9
  let sub9 := vrd9 - vrs9
  let inc9 := vrd9 + (1#9 : BitVec 9)
  let ultBit := sub9.map (BitVec.extractLsb' 8 1 ·)
  let aluRes :=
    hw_cond vrd
      | (sub === AluSub.MOV)  => vrs
      | (sub === AluSub.ADD)  => add9.map (BitVec.extractLsb' 0 8 ·)
      | (sub === AluSub.SUB)  => vrd - vrs
      | (sub === AluSub.AND)  => vrd &&& vrs
      | (sub === AluSub.OR)   => vrd ||| vrs
      | (sub === AluSub.XOR)  => vrd ^^^ vrs
      | (sub === AluSub.INC)  => inc9.map (BitVec.extractLsb' 0 8 ·)
      | (sub === AluSub.DEC)  => vrd - (1#8 : BitVec 8)
      | (sub === AluSub.SHL)  => (vrd.map (BitVec.extractLsb' 0 7 ·)) ++ (0#1 : BitVec 1)
      | (sub === AluSub.SHR)  => (0#1 : BitVec 1) ++ (vrd.map (BitVec.extractLsb' 1 7 ·))
      | (sub === AluSub.SHLC) => (vrd.map (BitVec.extractLsb' 0 7 ·)) ++ carry
      | (sub === AluSub.SHRC) => carry ++ (vrd.map (BitVec.extractLsb' 1 7 ·))
      | (sub === AluSub.NOT)  => ~~~vrd
  let aluCarry :=
    hw_cond carry
      | (sub === AluSub.ADD)   => add9.map (BitVec.extractLsb' 8 1 ·)
      | (sub === AluSub.SUB)   => ultBit
      | (sub === AluSub.INC)   => inc9.map (BitVec.extractLsb' 8 1 ·)
      | (sub === AluSub.DEC)   => Signal.mux (vrd === (0#8 : BitVec 8)) (Signal.lit dom 1#1) (Signal.lit dom 0#1)
      | (sub === AluSub.SHL)   => vrd.map (BitVec.extractLsb' 7 1 ·)
      | (sub === AluSub.SHR)   => vrd.map (BitVec.extractLsb' 0 1 ·)
      | (sub === AluSub.SHLC)  => vrd.map (BitVec.extractLsb' 7 1 ·)
      | (sub === AluSub.SHRC)  => vrd.map (BitVec.extractLsb' 0 1 ·)
      | (sub === AluSub.CMPEQ) => Signal.mux (vrd === vrs) (Signal.lit dom 1#1) (Signal.lit dom 0#1)
      | (sub === AluSub.CMPLT) => ultBit
      | (sub === AluSub.SETC)  => imm.map (BitVec.extractLsb' 4 1 ·)
  let stAlu :=
    packLaneWithReg pc1 r0 r1 r2 r3 rd aluRes outPin outOe delay zEvt inPin aluCarry hostTx zVld

  -- Op.ADDI
  let imm9 : Signal dom (BitVec 9) := (0#1 : BitVec 1) ++ imm
  let addi9 := vrd9 + imm9
  let stAddi :=
    packLaneWithReg pc1 r0 r1 r2 r3 rd
      (addi9.map (BitVec.extractLsb' 0 8 ·))
      outPin outOe delay zEvt inPin
      (addi9.map (BitVec.extractLsb' 8 1 ·))
      hostTx zVld

  -- Op.SETPIN / Op.SETOE
  let hi4 := imm.map (BitVec.extractLsb' 4 4 ·)
  let lo4 := imm.map (BitVec.extractLsb' 0 4 ·)
  let stSetPin :=
    packLaneSig pc1 r0 r1 r2 r3 ((outPin &&& (~~~lo4)) ||| (hi4 &&& lo4)) outOe delay zEvt inPin carry hostTx zVld
  let stSetOe :=
    packLaneSig pc1 r0 r1 r2 r3 outPin ((outOe &&& (~~~lo4)) ||| (hi4 &&& lo4)) delay zEvt inPin carry hostTx zVld

  -- Op.OUTBIT
  let obMsb   := imm.map (BitVec.extractLsb' 0 1 ·)
  let obOeSel := imm.map (BitVec.extractLsb' 1 1 ·)
  let obDly   : Signal dom (BitVec 8) := (0#2 : BitVec 2) ++ (imm.map (BitVec.extractLsb' 2 6 ·))
  let obBit   := Signal.mux (obMsb === (1#1 : BitVec 1))
                   (vrd.map (BitVec.extractLsb' 7 1 ·))
                   (vrd.map (BitVec.extractLsb' 0 1 ·))
  let obShift := Signal.mux (obMsb === (1#1 : BitVec 1))
                   ((vrd.map (BitVec.extractLsb' 0 7 ·)) ++ (0#1 : BitVec 1))
                   ((0#1 : BitVec 1) ++ (vrd.map (BitVec.extractLsb' 1 7 ·)))
  let obNewPin := Signal.mux (obOeSel === (1#1 : BitVec 1)) outPin (setBit4Sig outPin rs obBit)
  let obNewOe  := Signal.mux (obOeSel === (1#1 : BitVec 1)) (setBit4Sig outOe rs obBit) outOe
  let stOutBit :=
    packLaneWithReg pc1 r0 r1 r2 r3 rd obShift obNewPin obNewOe obDly zEvt inPin obBit hostTx zVld

  -- Op.INBIT
  let ibBit   := getBit4Sig inPin rs
  let ibShift := Signal.mux (obMsb === (1#1 : BitVec 1))
                   ((vrd.map (BitVec.extractLsb' 0 7 ·)) ++ ibBit)
                   (ibBit ++ (vrd.map (BitVec.extractLsb' 1 7 ·)))
  let ibVal   := Signal.mux (obOeSel === (1#1 : BitVec 1)) vrd ibShift
  let stInBit :=
    packLaneWithReg pc1 r0 r1 r2 r3 rd ibVal outPin outOe obDly zEvt inPin ibBit hostTx zVld

  -- Op.WAITPIN
  let wpCur  := getBit4Sig inPin rs
  let wpPrev := getBit4Sig prevInPin rs
  let wpRise := Signal.mux (wpPrev === (0#1 : BitVec 1)) (wpCur === (1#1 : BitVec 1)) (Signal.lit dom false)
  let wpFall := Signal.mux (wpPrev === (1#1 : BitVec 1)) (wpCur === (0#1 : BitVec 1)) (Signal.lit dom false)
  let wpMet  :=
    hw_cond wpFall
      | (rd === (0#2 : BitVec 2)) => (wpCur === (0#1 : BitVec 1))
      | (rd === (1#2 : BitVec 2)) => (wpCur === (1#1 : BitVec 1))
      | (rd === (2#2 : BitVec 2)) => wpRise
  let stWaitPin :=
    Signal.mux wpMet
      (packLaneSig pc1 r0 r1 r2 r3 outPin outOe imm zEvt inPin carry hostTx zVld)
      (packLaneSig pc  r0 r1 r2 r3 outPin outOe delay zEvt inPin carry hostTx zVld)

  -- Op.JMP
  let target := imm.map (BitVec.extractLsb' 0 6 ·)
  let vrsNz  := Signal.mux (vrs === (0#8 : BitVec 8)) (Signal.lit dom false) (Signal.lit dom true)
  let jmpTaken :=
    hw_cond (carry === (1#1 : BitVec 1))
      | (rd === (0#2 : BitVec 2)) => Signal.lit dom true
      | (rd === (1#2 : BitVec 2)) => vrsNz
      | (rd === (2#2 : BitVec 2)) => (vrs === (0#8 : BitVec 8))
  let stJmp :=
    packLaneSig (Signal.mux jmpTaken target pc1) r0 r1 r2 r3 outPin outOe delay zEvt inPin carry hostTx zVld

  -- Op.DJNZ
  let decV   := vrd - (1#8 : BitVec 8)
  let djnzPc := Signal.mux (decV === (0#8 : BitVec 8)) pc1 target
  let stDjnz :=
    packLaneWithReg djnzPc r0 r1 r2 r3 rd decV outPin outOe delay zEvt inPin carry hostTx zVld

  -- Op.WAITR
  let stWaitR :=
    packLaneSig pc1 r0 r1 r2 r3 outPin outOe vrd zEvt inPin carry hostTx zVld

  -- Op.EVTOUT
  let stEvtOut :=
    packLaneSig pc1 r0 r1 r2 r3 outPin outOe delay lo4 inPin carry hostTx zVld

  -- Op.WAITEVT
  let evtMasked := evtIn &&& lo4
  let evtHit    := Signal.mux (evtMasked === (0#4 : BitVec 4)) (Signal.lit dom false) (Signal.lit dom true)
  let stWaitEvt0 :=
    Signal.mux evtHit baseState
      (packLaneSig pc r0 r1 r2 r3 outPin outOe delay zEvt inPin carry hostTx zVld)
  let stWaitEvt1 :=
    packLaneSig pc1 r0 r1 r2 r3 outPin outOe delay zEvt inPin
      (Signal.mux evtHit (Signal.lit dom 1#1) (Signal.lit dom 0#1)) hostTx zVld
  let stWaitEvt2 :=
    packLaneSig pc1 r0 r1 r2 ((0#4 : BitVec 4) ++ evtIn) outPin outOe delay zEvt inPin carry hostTx zVld
  let stWaitEvt :=
    hw_cond stWaitEvt2
      | (rd === (0#2 : BitVec 2)) => stWaitEvt0
      | (rd === (1#2 : BitVec 2)) => stWaitEvt1

  -- Op.CODEC
  let stCodecFeed :=
    packLaneSig pc1 r0 r1 r2 ((r3.map (BitVec.extractLsb' 1 7 ·)) ++ cStuffReq)
      outPin outOe delay zEvt inPin cOutBit hostTx zVld
  let stCodecLo :=
    packLaneWithReg pc1 r0 r1 r2 r3 rd cCrcLo outPin outOe delay zEvt inPin carry hostTx zVld
  let stCodecHi :=
    packLaneWithReg pc1 r0 r1 r2 r3 rd cCrcHi outPin outOe delay zEvt inPin carry hostTx zVld
  let stCodecBit :=
    packLaneSig pc1 r0 r1 r2 r3 outPin outOe delay zEvt inPin cOutBit hostTx zVld
  let stCodec :=
    hw_cond baseState
      | (sub === CodecCmd.FEED)      => stCodecFeed
      | (sub === CodecCmd.CRC_LO)    => stCodecLo
      | (sub === CodecCmd.CRC_HI)    => stCodecHi
      | (sub === CodecCmd.NRZI_DEC)  => stCodecBit
      | (sub === CodecCmd.STUFF_BIT) => stCodecBit
      | (sub === CodecCmd.CRC_RAW)   => stCodecBit

  -- Op.HOST_IO
  let stHost0 :=
    packLaneSig pc1 r0 r1 r2 r3 outPin outOe delay zEvt inPin carry vrd (Signal.lit dom 1#1)
  let stHost1 :=
    packLaneWithReg pc1 r0 r1 r2 r3 rd hostRx outPin outOe delay zEvt inPin hostRxVld hostTx zVld
  let stHost2 :=
    packLaneWithReg pc1 r0 r1 r2 r3 rd ((0#4 : BitVec 4) ++ inPin) outPin outOe delay zEvt inPin carry hostTx zVld
  let stHost3 :=
    packLaneSig pc1 r0 r1 r2 r3
      (vrd.map (BitVec.extractLsb' 0 4 ·))
      (vrd.map (BitVec.extractLsb' 4 4 ·))
      delay zEvt inPin carry hostTx zVld
  let stHost :=
    hw_cond stHost3
      | (rs === (0#2 : BitVec 2)) => stHost0
      | (rs === (1#2 : BitVec 2)) => stHost1
      | (rs === (2#2 : BitVec 2)) => stHost2

  let execState :=
    hw_cond stHost
      | (op === Op.NOP)     => stNop
      | (op === Op.LDI)     => stLdi
      | (op === Op.ALU)     => stAlu
      | (op === Op.ADDI)    => stAddi
      | (op === Op.SETPIN)  => stSetPin
      | (op === Op.SETOE)   => stSetOe
      | (op === Op.OUTBIT)  => stOutBit
      | (op === Op.INBIT)   => stInBit
      | (op === Op.WAITPIN) => stWaitPin
      | (op === Op.JMP)     => stJmp
      | (op === Op.DJNZ)    => stDjnz
      | (op === Op.WAITR)   => stWaitR
      | (op === Op.EVTOUT)  => stEvtOut
      | (op === Op.WAITEVT) => stWaitEvt
      | (op === Op.CODEC)   => stCodec

  let activeState := Signal.mux (delay === (0#8 : BitVec 8)) execState delayStall
  Signal.mux en activeState stateBits

/-- Sequential registered Plumb protocol lane (`Signal.loop` + `Signal.register`). -/
def plumbLane {dom : DomainConfig}
    (softRst   : Signal dom Bool)
    (en        : Signal dom Bool)
    (inst      : Signal dom (BitVec 16))
    (inPin     : Signal dom (BitVec 4))
    (evtIn     : Signal dom (BitVec 4))
    (hostRx    : Signal dom (BitVec 8))
    (hostRxVld : Signal dom (BitVec 1))
    (crespBits : Signal dom (BitVec 18)) : Signal dom (BitVec 72) :=
  Signal.loop fun stateBits =>
    let nextState := laneStepSig en stateBits inst inPin evtIn hostRx hostRxVld crespBits
    Signal.register 0#72 (Signal.mux softRst (Signal.lit dom 0#72) nextState)

#writeVerilogDesign laneStepSig "rtl/gen/plumb_lane_step.sv"
#writeVerilogDesign plumbLane "rtl/gen/plumb_lane.sv"

end Plumb.RTL
