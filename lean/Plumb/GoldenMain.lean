import Plumb.Spec.System
import Plumb.Spec.SystemEth

/-!
# Plumb Golden Simulator CLI (`plumb-golden`)

Reads a cycle-by-cycle stimulus stream from stdin:
  `<rst_n:0|1> <ui_in_hex> <uio_in_hex>`
and emits the exact golden chip outputs after each rising clock edge:
  `<uo_out_hex> <uio_out_hex> <uio_oe_hex>`
Used directly by the Verilator + cocotb lockstep verification harness.
-/

open Plumb.Spec

private def parseHexByte (s : String) : Option (BitVec 8) :=
  let s : String := if s.startsWith "0x" || s.startsWith "0X" then (s.drop 2).toString else s
  let rec go (cs : List Char) (acc : Nat) : Option Nat :=
    match cs with
    | [] => some acc
    | c :: rest =>
      let d? :=
        if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
        else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
        else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
        else none
      match d? with
      | some d => go rest (acc * 16 + d)
      | none => none
  match go s.toList 0 with
  | some n => some (BitVec.ofNat 8 n)
  | none => none

private def hex2 (b : BitVec 8) : String :=
  let digits := "0123456789abcdef".toList
  let hi := digits.getD (b.toNat / 16) '0'
  let lo := digits.getD (b.toNat % 16) '0'
  String.ofList [hi, lo]

def main : IO Unit := do
  let stdin ← IO.getStdin
  -- SPIKE: `PLUMB_ETH=1` runs the model with the 10BASE-T serializer (`stepChipEth`).
  let eth := (← IO.getEnv "PLUMB_ETH") == some "1"
  let mut st : ChipState := {}
  let mut stE : ChipStateEth := {}
  while true do
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty || trimmed.startsWith "#" then continue
    let parts := trimmed.splitOn " " |>.filter (fun s => !s.isEmpty)
    if parts.length < 3 then
      throw <| IO.userError s!"Malformed stimulus line: '{trimmed}'"
    let rstN := parts[0]! != "0"
    let some uiIn := parseHexByte parts[1]!
      | throw <| IO.userError s!"Bad ui_in hex: '{parts[1]!}'"
    let some uioIn := parseHexByte parts[2]!
      | throw <| IO.userError s!"Bad uio_in hex: '{parts[2]!}'"
    let cfgMode := BitVec.extractLsb' 7 1 uiIn == 1#1
    let out ← if eth then do
        stE := stepChipEth stE rstN uiIn uioIn
        pure (chipOutputsEth stE cfgMode)
      else do
        st := stepChip st rstN uiIn uioIn
        pure (chipOutputs st cfgMode)
    let stdout ← IO.getStdout
    stdout.putStrLn s!"{hex2 out.uoOut} {hex2 out.uioOut} {hex2 out.uioOe}"
    stdout.flush
