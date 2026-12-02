import Plumb.Firmware.Programs

/-!
# Print the shipped firmware words (`plumb-firmware`)

Prints one line per program in `Plumb.Firmware.shipped`: the file stem, then its 16-bit words
in hex. `scripts/verify_asm_match.py` compares these with what `firmware/plumb_asm.py` assembles
from `firmware/programs/<stem>.pasm`.
-/

open Plumb.Firmware

def hex4 (w : BitVec 16) : String :=
  let s := String.ofList (Nat.toDigits 16 w.toNat)
  "0x" ++ String.ofList (List.replicate (4 - s.length) '0') ++ s.toUpper

def main : IO Unit := do
  for (name, words) in shipped do
    IO.println (name ++ " " ++ " ".intercalate (words.map hex4))
