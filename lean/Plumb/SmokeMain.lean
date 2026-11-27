import Plumb.Smoke

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Plumb.Smoke

def main : IO Unit := do
  -- Pulse start=true at t=1 with byte 0xA5 (0b10100101): LSB-first UART frame is
  -- start(0), 1, 0, 1, 0, 0, 1, 0, 1, stop(1)
  let start : Signal defaultDomain Bool := ⟨fun t => t == 1⟩
  let data  : Signal defaultDomain (BitVec 8) := ⟨fun _ => 0xA5#8⟩
  let tx := uartTxSmoke start data
  let mut bits : Array Nat := #[]
  for t in [2:12] do
    let b := if tx.atTime t then 1 else 0
    bits := bits.push b
  let expected : Array Nat := #[0, 1, 0, 1, 0, 0, 1, 0, 1, 1]
  if bits != expected then
    throw <| IO.userError s!"UART TX smoke mismatch: got {bits}, expected {expected}"
  IO.println s!"Plumb Sparkle UART TX smoke test PASSED! Frame bits: {bits}"
