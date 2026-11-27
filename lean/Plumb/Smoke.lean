import Sparkle
import Sparkle.Compiler.Elab

namespace Plumb.Smoke

open Sparkle.Core.Domain
open Sparkle.Core.Signal

/-- Minimal Sparkle UART TX serializer smoke test (10-bit shift register: start + 8 data + stop). -/
def uartTxSmoke {dom : DomainConfig}
    (start : Signal dom Bool)
    (data  : Signal dom (BitVec 8)) : Signal dom Bool :=
  let shreg : Signal dom (BitVec 10) :=
    Signal.loop fun sr =>
      let loaded : Signal dom (BitVec 10) := (1#1 : BitVec 1) ++ data ++ (0#1 : BitVec 1)
      let shifted : Signal dom (BitVec 10) := (1#1 : BitVec 1) ++ (sr.map (BitVec.extractLsb' 1 9 ·))
      Signal.register 0x3FF#10 (Signal.mux start loaded shifted)
  (shreg.map (BitVec.extractLsb' 0 1 ·)) === (1#1 : BitVec 1)

#writeVerilogDesign uartTxSmoke "rtl/gen/smoke_uart_tx.sv"

end Plumb.Smoke
