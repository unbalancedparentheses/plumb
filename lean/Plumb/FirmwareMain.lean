import Plumb.Firmware.Programs
import Plumb.Spec.Verifier

/-!
# Print the shipped firmware words (`plumb-firmware`)

Prints one line per program in `Plumb.Firmware.shipped`: the file stem, then its 16-bit words
in hex. `scripts/verify_asm_match.py` compares these with what `firmware/plumb_asm.py` assembles
from `firmware/programs/<stem>.pasm`.

`plumb-firmware check` reads lines `name w0 w1 ...` (hex words) on standard input and prints, for
each, `name PASS|FAIL <status>`: the verdict of `Plumb.Spec.checkProgram` (the on-chip load-time
checker) and the status byte the chip reads back after loading those words (`ckStatus`, override
off), in hex.
-/

open Plumb.Firmware Plumb.Spec

def hex4 (w : BitVec 16) : String :=
  let s := String.ofList (Nat.toDigits 16 w.toNat)
  "0x" ++ String.ofList (List.replicate (4 - s.length) '0') ++ s.toUpper

def hex2 (b : BitVec 8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  "0x" ++ String.ofList (List.replicate (2 - s.length) '0') ++ s.toUpper

def parseHex (s : String) : Option Nat :=
  let t := if s.startsWith "0x" || s.startsWith "0X" then s.drop 2 else s
  t.foldl (fun acc c => acc.bind fun a =>
    if c.isDigit then some (16 * a + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (16 * a + (c.toNat - 'a'.toNat + 10))
    else if 'A' ≤ c && c ≤ 'F' then some (16 * a + (c.toNat - 'A'.toNat + 10))
    else none) (some 0)

partial def checkLoop (stdin : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  match (line.trim.splitOn " ").filter (· ≠ "") with
  | [] => checkLoop stdin
  | name :: ws =>
    let words := ws.filterMap parseHex |>.map (BitVec.ofNat 16)
    let ok := checkProgram words
    let st := ckStatus (ckFeed {} 0 words) false
    IO.println s!"{name} {if ok then "PASS" else "FAIL"} {hex2 st}"
    checkLoop stdin

def main (args : List String) : IO Unit := do
  match args with
  | ["check"] => checkLoop (← IO.getStdin)
  | _ =>
    for (name, words) in shipped do
      IO.println (name ++ " " ++ " ".intercalate (words.map hex4))
