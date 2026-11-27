import Sparkle
import Sparkle.Compiler.Elab
import Plumb.Spec.Crossbar

/-!
# Synthesizable Sparkle Pin Crossbar & Inter-Lane Event Crossbar (`Plumb.RTL.Crossbar`)
-/

namespace Plumb.RTL

open Sparkle.Core.Domain
open Sparkle.Core.Signal

/-- Synthesizable 16-to-1 bit multiplexer using pure Signal-DSL operators. -/
@[inline] def mux16Sig {dom : DomainConfig}
    (bits : Signal dom (BitVec 16))
    (sel  : Signal dom (BitVec 4)) : Signal dom (BitVec 1) :=
  hw_cond (bits.map (BitVec.extractLsb' 15 1 ·))
    | (sel === (0x0#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 0  1 ·)
    | (sel === (0x1#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 1  1 ·)
    | (sel === (0x2#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 2  1 ·)
    | (sel === (0x3#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 3  1 ·)
    | (sel === (0x4#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 4  1 ·)
    | (sel === (0x5#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 5  1 ·)
    | (sel === (0x6#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 6  1 ·)
    | (sel === (0x7#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 7  1 ·)
    | (sel === (0x8#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 8  1 ·)
    | (sel === (0x9#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 9  1 ·)
    | (sel === (0xA#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 10 1 ·)
    | (sel === (0xB#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 11 1 ·)
    | (sel === (0xC#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 12 1 ·)
    | (sel === (0xD#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 13 1 ·)
    | (sel === (0xE#4 : BitVec 4)) => bits.map (BitVec.extractLsb' 14 1 ·)

/-- Synthesizable 16×16 Pin Crossbar: routes `src[15:0]` according to 16 packed 4-bit selectors. -/
def route16Sig {dom : DomainConfig}
    (src   : Signal dom (BitVec 16))
    (sel64 : Signal dom (BitVec 64)) : Signal dom (BitVec 16) :=
  let b0  := mux16Sig src (sel64.map (BitVec.extractLsb' 0  4 ·))
  let b1  := mux16Sig src (sel64.map (BitVec.extractLsb' 4  4 ·))
  let b2  := mux16Sig src (sel64.map (BitVec.extractLsb' 8  4 ·))
  let b3  := mux16Sig src (sel64.map (BitVec.extractLsb' 12 4 ·))
  let b4  := mux16Sig src (sel64.map (BitVec.extractLsb' 16 4 ·))
  let b5  := mux16Sig src (sel64.map (BitVec.extractLsb' 20 4 ·))
  let b6  := mux16Sig src (sel64.map (BitVec.extractLsb' 24 4 ·))
  let b7  := mux16Sig src (sel64.map (BitVec.extractLsb' 28 4 ·))
  let b8  := mux16Sig src (sel64.map (BitVec.extractLsb' 32 4 ·))
  let b9  := mux16Sig src (sel64.map (BitVec.extractLsb' 36 4 ·))
  let b10 := mux16Sig src (sel64.map (BitVec.extractLsb' 40 4 ·))
  let b11 := mux16Sig src (sel64.map (BitVec.extractLsb' 44 4 ·))
  let b12 := mux16Sig src (sel64.map (BitVec.extractLsb' 48 4 ·))
  let b13 := mux16Sig src (sel64.map (BitVec.extractLsb' 52 4 ·))
  let b14 := mux16Sig src (sel64.map (BitVec.extractLsb' 56 4 ·))
  let b15 := mux16Sig src (sel64.map (BitVec.extractLsb' 60 4 ·))
  b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 ++
  b7  ++ b6  ++ b5  ++ b4  ++ b3  ++ b2  ++ b1 ++ b0

/-- Synthesizable 4-lane Inter-Lane Event Crossbar. -/
def eventXbarSig {dom : DomainConfig}
    (e0 e1 e2 e3 : Signal dom (BitVec 4)) : Signal dom (BitVec 4) :=
  e0 ||| e1 ||| e2 ||| e3

#writeVerilogDesign route16Sig "rtl/gen/plumb_pin_xbar.sv"
#writeVerilogDesign eventXbarSig "rtl/gen/plumb_event_xbar.sv"

end Plumb.RTL
