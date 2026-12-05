import Plumb.Timing.Check
import Plumb.Timing.HostTx
import Plumb.Timing.Fixtures
import Plumb.Timing.SchedBuild
import Plumb.Timing.SchedKernel

/-!
# Timing checker CLI (`plumb-timing`)

```
plumb-timing rx pin=0 head=0 data=8 stop=1 plo=7.9 phi=8.5 WORD...
plumb-timing tx pin=0 head=3 bit=8 data=8 stop=1 WORD...
plumb-timing hosttx head=38 bit=5 WORD...
plumb-timing sched [heads=H,H..] [valid=A,A..] WORD...
plumb-timing fixtures
```

`hosttx` runs the `HOST_TX` cadence checker (`Plumb.Timing.HostTx`) from the reset lane state to
the parking loop at `head`, prints every `HOST_TX` (cycle, byte), and passes if the run parks
and the cadence fits a serializer with bit period `bit` cycles (`checkHostTx` on the printed
events, sound by `checkHostTx_sound`, and `cadenceOk`).

`fixtures` prints each fixture in `Plumb.Timing.Fixtures` (stem, then its words in hex) for
`scripts/verify_asm_match.py`.

`WORD`s are the program's 16-bit instruction words in hex (`8c0a` or `0x8c0a`), word 0 first.
The verdict is `checkRx` / `checkTx` — the functions `Plumb.Timing.RxSound.checkRx_sound` and
`Plumb.Timing.TxSound.checkTx_sound` prove sound — compiled; exit code 0 on PASS, 1 on FAIL,
2 on a usage error. For `sched` the verdict is `checkProgram` on the certificate `buildCert`
produces (`Plumb.Timing.cert_from_reset`, `sched_edge`), and the schedule printed is read off that
checked certificate. The lines explaining the verdict are computed separately from the same
schedule and are not part of what is proved.
-/

open Plumb.Spec Plumb.Firmware Plumb.Timing

/-! ## Rationals for printing -/

def pad3 (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (3 - s.length) '0') ++ s

def qDec (q : Q) : String :=
  if q.den = 0 then "inf" else
  let x := (q.num * 1000 + q.den / 2) / q.den
  s!"{x / 1000}.{pad3 (x % 1000)}"

def qStr (q0 : Q) : String :=
  let g := Nat.gcd q0.num q0.den
  let q : Q := if g = 0 then q0 else ⟨q0.num / g, q0.den / g⟩
  if q.den = 1 then toString q.num else s!"{q.num}/{q.den} ≈ {qDec q}"

def qLe (p q : Q) : Bool := p.num * q.den ≤ q.num * p.den
def qMax (p q : Q) : Q := if qLe p q then q else p
def qMin (p q : Q) : Q := if qLe p q then p else q

/-- `"7.9"`, `"79/10"` or `"8"`. -/
def parseQ (s : String) : Option Q :=
  match s.splitOn "/" with
  | [n, d] => do
    let n ← n.toNat?; let d ← d.toNat?
    if d = 0 then none else some ⟨n, d⟩
  | [x] =>
    match x.splitOn "." with
    | [i] => (·, 1) <$> i.toNat? |>.map fun (n, d) => ⟨n, d⟩
    | [i, f] => do
      let iv ← i.toNat?; let fv ← f.toNat?
      let d := 10 ^ f.length
      some ⟨iv * d + fv, d⟩
    | _ => none
  | _ => none

def parseHexWord (s : String) : Option (BitVec 16) :=
  let s : String := if s.startsWith "0x" || s.startsWith "0X" then (s.drop 2).toString else s
  let digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  if s.isEmpty || s.length > 4 then none else
  s.foldl (fun acc c => do let a ← acc; let d ← digit c; pure (a * 16 + d)) (some 0)
    |>.map (BitVec.ofNat 16)

def hex4 (w : BitVec 16) : String :=
  let s := String.ofList (Nat.toDigits 16 w.toNat)
  String.ofList (List.replicate (4 - s.length) '0') ++ s

/-! ## Diagnosing where the abstract run stops -/

/-- `seg`, but on failure report the pc and cycle where it could not continue. -/
def segDiag (rom : BitVec 6 → BitVec 16) (head : BitVec 6) :
    Nat → Bool → Nat → AState → Except String (List AState)
  | 0, _, t, _ => .error s!"ran out of fuel at cycle +{t}"
  | fuel + 1, first, t, a =>
    if !first && atStop rom head a then .ok [a]
    else match astep rom first a with
      | some a' => (a :: ·) <$> segDiag rom head fuel false (t + 1) a'
      | none =>
        .error s!"cannot analyse the instruction at pc {a.pc.toNat} (word {hex4 (rom a.pc)}) \
          at cycle +{t}: it is not modelled (ALU, ADDI, WAITEVT, CODEC, HOST_IO sub 3), it \
          branches or delays on a value the checker does not know, or it waits (WAITPIN) \
          where no wait is expected"

def rxShapeError (rom : BitVec 6 → BitVec 16) (c : RxContract) : String :=
  if !isWaitOn 3#2 c.pin (rom c.head) then
    s!"the loop head (pc {c.head.toNat}, word {hex4 (rom c.head)}) is not WAITPIN_FALL on pin {c.pin.toNat}"
  else match segDiag rom c.head c.fuel true 0 (topState c.head) with
  | .error e => e
  | .ok tr0 =>
    match tr0.getLast? with
    | none => "empty trace"
    | some e0 =>
      if !(isWaitOn 1#2 c.pin (rom e0.pc)) || e0.pc == c.head then
        s!"after the START edge the program reaches pc {e0.pc.toNat} (word {hex4 (rom e0.pc)}) \
          at cycle +{tr0.length - 1}; v0 of the checker needs a WAITPIN_HI on pin \
          {c.pin.toNat} there (re-synchronising on STOP) before returning to the head"
      else match segDiag rom c.head c.fuel true 0 e0 with
      | .error e => "after WAITPIN_HI: " ++ e
      | .ok tr1 =>
        match tr1.getLast? with
        | some e1 => s!"after WAITPIN_HI the program stops at pc {e1.pc.toNat} instead of the head"
        | none => "empty trace"

def abitStr : ABit → String
  | .const b => toString b.toNat
  | .rxBit k => s!"bit {k} of the byte"
  | .top => "unknown"

/-! ## Reports -/

def rxReport (rom : BitVec 6 → BitVec 16) (c : RxContract) : List String :=
  match analyzeRx rom c with
  | none => ["cannot analyse: " ++ rxShapeError rom c]
  | some t =>
    let aL := c.pLo.num; let bL := c.pLo.den; let aH := c.pHi.num; let bH := c.pHi.den
    let F := c.frameLen
    let W := t.waitHi; let L := t.tail
    let sched := s!"schedule (cycles after the START edge is seen): samples at " ++
      ", ".intercalate (t.samples.map (s!"+{·}")) ++
      s!"; WAITPIN_HI at +{W}; back at the head {L} cycles after it releases " ++
      s!"(at +{W + L} if the line is already high)"
    let idx := (List.range t.samples.length).zip t.samples
    let sampleMsgs := idx.filterMap fun (k, τ) =>
      if (k + 1) * aH ≤ τ * bH && (τ + 1) * bL ≤ (k + 2) * aL then none
      else some s!"FAIL sample {k} at +{τ} is not inside data cell {k + 1} for every P in \
        [{qStr c.pLo}, {qStr c.pHi}]: needs {k + 1}·P ≤ {τ} and {τ + 1} ≤ {k + 2}·P"
    let lenMsg := if t.samples.length = c.nData then [] else
      [s!"FAIL {t.samples.length} samples of pin {c.pin.toNat}, contract has {c.nData} data bits"]
    let wMsg := if c.nData * aH ≤ W * bH then [] else
      [s!"FAIL WAITPIN_HI at +{W} can run before the last data cell starts \
        ({c.nData}·Phi = {qStr ⟨c.nData * aH, bH⟩})"]
    let earliest := F * aL / bL
    let b2bMsg := if (W + L) * bL ≤ F * aL then [] else
      [s!"FAIL back-to-back: the lane is back at its wait head at +{W + L} (WAITPIN_HI at +{W} \
        releasing at once, then {L} cycles), but the next frame's START edge can be detected \
        as early as cycle +{earliest} (F·Plo = {F}·{qDec c.pLo} = {qDec ⟨F * aL, bL⟩}, start \
        phase near 1); needs P ≥ {qStr ⟨W + L, F⟩}"]
    let tailMsg := if L * bL ≤ c.nStop * aL then [] else
      [s!"FAIL {L} cycles from WAITPIN_HI to the head exceed the STOP time {c.nStop}·Plo"]
    let rangeMsg := if c.pLo.den = 0 || c.pHi.den = 0 || c.pLo.num < c.pLo.den ||
        c.nStop = 0 || !qLe c.pLo c.pHi || L = 0 then
      ["FAIL contract malformed: need 1 ≤ Plo ≤ Phi, nStop ≥ 1"] else []
    -- the widest range this schedule passes
    let lo := idx.foldl (fun q (k, τ) => qMax q ⟨τ + 1, k + 2⟩)
      (qMax ⟨1, 1⟩ (qMax ⟨W + L, F⟩ ⟨L, c.nStop⟩))
    let hi := idx.foldl (fun q (k, τ) => qMin q ⟨τ, k + 1⟩)
      (if c.nData = 0 then ⟨1000000, 1⟩ else ⟨W, c.nData⟩)
    let best := if qLe lo hi then
        s!"this schedule passes exactly for bit periods P in [{qStr lo}, {qStr hi}] cycles"
      else "this schedule passes for no bit period"
    [sched] ++ lenMsg ++ sampleMsgs ++ wMsg ++ b2bMsg ++ tailMsg ++ rangeMsg ++ [best]

def txReport (rom : BitVec 6 → BitVec 16) (c : TxContract) : List String :=
  match analyzeTx rom c with
  | none =>
    let why := if !(BitVec.extractLsb' 12 4 (rom c.head) == Op.HOST_IO &&
        BitVec.extractLsb' 8 2 (rom c.head) == 1#2) then
        s!"the loop head (pc {c.head.toNat}) is not HOST_RX"
      else match segDiag rom c.head c.fuel true 0 (txStart c) with
        | .error e => e
        | .ok tr => match tr.getLast? with
          | some e => if e.pc != c.head then
              s!"the frame stops at a WAITPIN (pc {e.pc.toNat}) before returning to the head"
            else "the pin is never driven low (no START edge)"
          | none => "empty trace"
    ["cannot analyse: " ++ why]
  | some (t0, T) =>
    let sched := s!"schedule (cycles after HOST_RX reads a byte): START edge at +{t0}, \
      back at the head at +{T}"
    match seg rom c.head c.fuel true (txStart c) with
    | none => [sched]
    | some tr =>
      let bad := ((List.range tr.length).zip tr).find? fun (τ, a) =>
        !(a.out c.pin == txWaveA c t0 τ && a.oe c.pin == .const 1#1)
      let badMsg := match bad with
        | some (τ, a) => [s!"FAIL at +{τ} the pin is {abitStr (a.out c.pin)} (enable \
            {abitStr (a.oe c.pin)}), the frame needs {abitStr (txWaveA c t0 τ)}"]
        | none => []
      let stopMsg := if t0 + c.frameLen * c.bitLen ≤ T then [] else
        [s!"FAIL back at the head at +{T}, before the STOP bit ends at \
          +{t0 + c.frameLen * c.bitLen}"]
      [sched] ++ badMsg ++ stopMsg

/-! ## Edge schedules (`sched`) -/

def opName (inst : BitVec 16) : String :=
  let op := (BitVec.extractLsb' 12 4 inst).toNat
  let rd := (BitVec.extractLsb' 10 2 inst).toNat
  let rs := (BitVec.extractLsb' 8 2 inst).toNat
  match op with
  | 0 => "NOP" | 1 => "LDI" | 2 => "ALU" | 3 => "ADDI" | 4 => "SETPIN" | 5 => "SETOE"
  | 6 => "OUTBIT" | 7 => "INBIT" | 8 => "WAITPIN"
  | 9 => (match rd with | 0 => "JMP" | 1 => "JNZ" | 2 => "JZ" | _ => "JC")
  | 10 => "DJNZ" | 11 => "WAITR"
  | 12 => "EVTOUT" | 13 => (match rd with | 0 => "WAITEVT" | 1 => "POLLEVT" | _ => "READEVT")
  | 14 => "CODEC"
  | _ => match rs with | 0 => "HOST_TX" | 1 => "HOST_RX" | 2 => "HOST_IN" | _ => "HOST_PINS"

def abitTok : ABit → String
  | .const b => toString b.toNat
  | .rxBit k => s!"b{k}"
  | .top => "?"

def pinsTok (f : BitVec 2 → ABit) : String :=
  "[" ++ ",".intercalate ((List.range 4).map fun j => abitTok (f (BitVec.ofNat 2 j))) ++ "]"

def ivl (lo hi : Nat) : String := if lo == hi then toString lo else s!"{lo}..{hi}"

def tagStr (rom : BitVec 6 → BitVec 16) : Option (BitVec 6) → String
  | none => "reset"
  | some p => s!"pc {p.toNat} ({opName (rom p)})"

/-- A self-loop of a stalled wait (offset 1 at its own address). -/
def isStall (rom : BitVec 6 → BitVec 16) (n : Node) : Bool :=
  n.tag == some n.st.pc && n.lo == 1 && n.hi == 1 &&
    (BitVec.extractLsb' 12 4 (rom n.st.pc) == Op.WAITPIN ||
     BitVec.extractLsb' 12 4 (rom n.st.pc) == Op.WAITEVT)

def keyLe (a b : (Nat × Nat × Nat) × String) : Bool :=
  a.1.1 < b.1.1 || (a.1.1 == b.1.1 && (a.1.2.1 < b.1.2.1 ||
    (a.1.2.1 == b.1.2.1 && a.1.2.2 ≤ b.1.2.2)))

def sortU (l : List ((Nat × Nat × Nat) × String)) : List String :=
  ((l.mergeSort keyLe).map (·.2)).eraseDups

def schedReport (rom : BitVec 6 → BitVec 16) (sp : Spec) (cert : Array Node) : List String :=
  Id.run do
  let nodes := cert.toList
  let tags := (nodes.map (·.tag)).eraseDups.mergeSort (fun a b => tagN a ≤ tagN b)
  let mut out : List String := [s!"{cert.size} abstract states; the lane issues a stop " ++
    s!"instruction at least every {maxHi cert} cycles (clock_bounded)"]
  for t in tags do
    let mine := nodes.filter (·.tag == t)
    let writes := (mine.filter (fun n => writeIssue rom n.st)).map fun n =>
      let pins := match asucc rom sp.valid n.st with
        | some [a'] => s!"  -> out {pinsTok a'.out} oe {pinsTok a'.oe}"
        | _ => ""
      ((n.lo, n.hi, n.st.pc.toNat),
       s!"    +{ivl n.lo n.hi}  pc {n.st.pc.toNat} {opName (rom n.st.pc)} ({hex4 (rom n.st.pc)})" ++
         s!"  gap {ivl n.glo n.ghi}" ++ pins)
    let ends := (mine.filter (fun n => stopIssue rom sp n.st && !(t == none && n.lo == 0) &&
        !isStall rom n)).map fun n =>
      ((n.lo, n.hi, n.st.pc.toNat),
       s!"    end +{ivl n.lo n.hi}: at stop pc {n.st.pc.toNat} ({opName (rom n.st.pc)})")
    let ws := sortU writes
    let es := sortU ends
    if ws.isEmpty && es.isEmpty then continue
    out := out ++ [s!"  segment from {tagStr rom t}: {ws.length} pin writes"] ++ ws ++ es
  return out

def parseList (s : Option String) : List (BitVec 6) :=
  match s with
  | none => []
  | some s => (s.splitOn ",").filterMap fun x => x.trimAscii.toString.toNat?.map (BitVec.ofNat 6)

/-! ## Kernel-checkable certificates (`sched-lean`) -/

def encAVal : AVal → Nat
  | .top => 0
  | .const v => 1 + v.toNat
  | .rx k => 512 + k

def encABit : ABit → Nat
  | .top => 0
  | .const b => 1 + b.toNat
  | .rxBit k => 16 + k

/-- The inverse of `Plumb.Timing.decodeNode`. -/
def encodeNode (n : Node) : Nat :=
  let a := n.st
  let fs : List Nat :=
    [a.pc.toNat, a.delay.toNat, encAVal (a.reg 0#2), encAVal (a.reg 1#2), encAVal (a.reg 2#2),
     encAVal (a.reg 3#2), encABit a.carry, encABit (a.out 0#2), encABit (a.out 1#2),
     encABit (a.out 2#2), encABit (a.out 3#2), encABit (a.oe 0#2), encABit (a.oe 1#2),
     encABit (a.oe 2#2), encABit (a.oe 3#2), (match n.tag with | none => 0 | some p => 1 + p.toNat),
     n.lo, n.hi, n.glo, n.ghi, n.run, n.succ.length] ++ n.succ
  (fs.foldr (fun f acc => acc * 2 ^ 24 + f) 0)

def hexNat (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def chunks {α : Type} (l : List α) (k : Nat) : List (List α) :=
  go l (l.length + 1)
where
  go : List α → Nat → List (List α)
    | [], _ => []
    | _, 0 => []
    | l, f + 1 => l.take k :: go (l.drop k) f

/-- Chunks (of 64 nodes) per part, for certificates checked in parallel parts. -/
def partChunks : Nat := 8

/-- Lean modules whose theorem `check` is `checkProgramC … = true`, by `decide +kernel` (in one
    module, or for a large certificate in parts checked in parallel). Output: each file preceded
    by a line `--- FILE <path relative to lean/Plumb/Timing/Certs/>`. -/
def certModule (modName stem : String) (words : List (BitVec 16)) (sp : Spec)
    (cert : Array Node) : String := Id.run do
  let bv6 (l : List (BitVec 6)) : String :=
    "[" ++ ", ".intercalate (l.map fun p => s!"{p.toNat}#6") ++ "]"
  let ws := ", ".intercalate (words.map fun w => "0x" ++ hex4 w ++ "#16")
  let data := chunks (cert.toList.map encodeNode) 64
  let chunkDefs := String.join ((data.zipIdx).map fun (c, i) =>
    s!"def c{i} : List Nat := [" ++ ", ".intercalate (c.map hexNat) ++ "]\n")
  let body := ", ".intercalate ((List.range data.length).map fun i => s!"c{i}")
  let k := (data.length + partChunks - 1) / partChunks
  let ns := s!"Plumb.Timing.Certs.{modName}"
  let doc := s!"/-!\n# Kernel-checked edge schedule certificate: `{stem}.pasm`\n\n" ++
    s!"Generated by `scripts/gen_sched_certs.py` (`plumb-timing sched-lean`) from " ++
    s!"`firmware/programs/{stem}.pasm`; do not edit. {cert.size} nodes, " ++
    s!"stop at least every {maxHi cert} cycles. `check` is evaluated by the kernel (`decide " ++
    "+kernel`): no compiled code is trusted. `ok` feeds `Plumb.Timing.cert_from_resetG` and the " ++
    "chip/RTL theorems of `Plumb.Timing.SchedChip`." ++
    (if (data.length + partChunks - 1) / partChunks ≤ 1 then ""
     else s!" The certificate is checked in {(data.length + partChunks - 1) / partChunks} " ++
       "parts (`Part0`, `Part1`, ...), in parallel.") ++ "\n-/\n\n"
  let defs := s!"/-- The words of `firmware/programs/{stem}.pasm`. -/\n" ++
    s!"def words : List (BitVec 16) := [{ws}]\n\n" ++
    s!"def spec : Spec := \{ heads := {bv6 sp.heads}, valid := {bv6 sp.valid} }\n\n" ++
    "/-- The certificate, one number per node (`Plumb.Timing.decodeNode`), 64 nodes per chunk. -/\n" ++
    chunkDefs ++ "\n" ++ s!"def certData : List (List Nat) := [{body}]\n\n"
  let okThm := "theorem ok : ProgramOk (romOf words) spec (getC (decodeC certData))\n" ++
    "    (decodeC certData).flatten :=\n  checkProgramC_ok check\n\n"
  let opn := s!"namespace {ns}\n\nopen Plumb.Timing Plumb.Firmware\n\n"
  if k ≤ 1 then
    return s!"--- FILE {modName}.lean\n" ++
      "import Plumb.Timing.SchedKernel\nimport Plumb.Firmware.Programs\n\n" ++ doc ++ opn ++ defs ++
      "theorem check : checkProgramC (romOf words) spec (decodeC certData) = true := by\n" ++
      "  decide +kernel\n\n" ++ okThm ++ s!"end {ns}\n"
  let mut out := s!"--- FILE {modName}/Data.lean\n" ++
    "import Plumb.Timing.SchedKernel\nimport Plumb.Firmware.Programs\n\n" ++
    s!"/-! Certificate data of `{stem}.pasm` (`{ns}`); generated, do not edit. -/\n\n" ++
    opn ++ defs ++ s!"end {ns}\n"
  for i in List.range k do
    out := out ++ s!"--- FILE {modName}/Part{i}.lean\n" ++ s!"import {ns}.Data\n\n" ++
      s!"/-! Part {i} of {k} of the certificate of `{stem}.pasm`: chunks {i * partChunks} .. " ++
      s!"{i * partChunks + partChunks - 1}; generated, do not edit. -/\n\n" ++ opn ++
      s!"theorem part{i} : partOk (romOf words) spec (decodeC certData) {partChunks} {i} = true := by\n" ++
      "  decide +kernel\n\n" ++ s!"end {ns}\n"
  let imports := String.join ((List.range k).map fun i => s!"import {ns}.Part{i}\n")
  let cases := String.join ((List.range k).map fun i => s!"    | {i}, _ => part{i}\n")
  out := out ++ s!"--- FILE {modName}.lean\n" ++ imports ++ "\n" ++ doc ++
    opn ++
    s!"theorem cover : partsCover (decodeC certData) {partChunks} {k} = true := by\n" ++
    "  decide +kernel\n\n" ++
    "theorem check : checkProgramC (romOf words) spec (decodeC certData) = true :=\n" ++
    "  checkProgramC_of_parts (fun i hi =>\n    match i, hi with\n" ++ cases ++
    s!"    | _ + {k}, h => absurd h (by omega)) cover\n\n" ++ okThm ++ s!"end {ns}\n"
  return out

/-! ## Main -/

def getKV (args : List String) (k : String) : Option String :=
  args.findSome? fun a => if a.startsWith (k ++ "=") then some (a.drop (k.length + 1)).toString else none

def usage : String :=
  "usage: plumb-timing rx pin=P head=H data=N stop=S plo=Q phi=Q WORD...\n" ++
  "       plumb-timing tx pin=P head=H bit=B data=N stop=S WORD...\n" ++
  "       plumb-timing hosttx head=H bit=B [fuel=F] WORD...\n" ++
  "       plumb-timing sched [heads=H,..] [valid=A,..] WORD...\n" ++
  "       plumb-timing sched-lean module=M stem=S [heads=H,..] [valid=A,..] WORD..."

def main (argv : List String) : IO UInt32 := do
  let fail (m : String) : IO UInt32 := do IO.eprintln m; IO.eprintln usage; pure 2
  match argv with
  | ["fixtures"] =>
    for (name, words) in fixtures do
      IO.println (name ++ " " ++ " ".intercalate (words.map fun w => "0x" ++ hex4 w))
    pure 0
  | kind :: rest =>
    let kvs := rest.filter (·.contains '=')
    let ws := (rest.filter (!·.contains '=')).map parseHexWord
    if ws.any Option.isNone then return ← fail "bad instruction word"
    let words := ws.filterMap id
    if words.length > 64 then return ← fail "more than 64 words"
    let rom := romOf words
    let nat (k : String) (d : Nat) : Nat := ((getKV kvs k).bind String.toNat?).getD d
    let pin : BitVec 2 := BitVec.ofNat 2 (nat "pin" 0)
    let head : BitVec 6 := BitVec.ofNat 6 (nat "head" 0)
    if kind == "rx" then
      let some lo := (getKV kvs "plo").bind parseQ | fail "missing plo"
      let some hi := (getKV kvs "phi").bind parseQ | fail "missing phi"
      let c : RxContract := { pin, head, nData := nat "data" 8, nStop := nat "stop" 1,
                              pLo := lo, pHi := hi }
      let ok := checkRx rom c
      IO.println s!"rx contract: pin {pin.toNat}, head {head.toNat}, {c.nData} data + \
        {c.nStop} stop bits, back-to-back frames, bit period P in [{qStr lo}, {qStr hi}] cycles, \
        any start phase"
      for l in rxReport rom c do IO.println ("  " ++ l)
      IO.println (if ok then "PASS (checkRx = true; sound by Plumb.Timing.checkRx_sound)"
                  else "FAIL (checkRx = false)")
      pure (if ok then 0 else 1)
    else if kind == "tx" then
      let c : TxContract := { pin, head, bitLen := nat "bit" 8, nData := nat "data" 8,
                              nStop := nat "stop" 1 }
      let ok := checkTx rom c
      IO.println s!"tx contract: pin {pin.toNat}, head {head.toNat}, {c.nData} data + \
        {c.nStop} stop bits, exactly {c.bitLen} cycles per bit"
      for l in txReport rom c do IO.println ("  " ++ l)
      IO.println (if ok then "PASS (checkTx = true; sound by Plumb.Timing.checkTx_sound)"
                  else "FAIL (checkTx = false)")
      pure (if ok then 0 else 1)
    else if kind == "hosttx" then
      let c : HostTxContract := { head, fuel := nat "fuel" 4000 }
      let bit := nat "bit" 5
      IO.println s!"hosttx contract: run from reset to the parking loop at {head.toNat}, \
        serializer bit period {bit} cycles (byte j+1 while byte j is on the wire)"
      match analyzeHostTx rom c with
      | none =>
        IO.println "  the run from reset does not reach the head with every HOST_TX byte known"
        IO.println "FAIL (analyzeHostTx = none)"
        pure 1
      | some ps =>
        let evs := schedOf 0 ps
        IO.println s!"  {ps.length} cycles to the head, {evs.length} HOST_TX:"
        for (t, v) in evs do
          IO.println s!"    cycle {t}: 0x{(hex4 (BitVec.ofNat 16 v.toNat)).drop 2}"
        let ok := checkHostTx rom c evs && cadenceOk bit evs
        if !parks rom head then IO.println "  the head is not an unconditional JMP to itself"
        IO.println (if ok then "PASS (checkHostTx = true, cadenceOk = true; sound by \
          Plumb.Timing.checkHostTx_sound, Plumb.Proofs.EthFeeder.sched_implies_SchedHyp)"
          else "FAIL (checkHostTx / cadenceOk = false)")
        pure (if ok then 0 else 1)
    else if kind == "sched" then
      let sp : Spec := { heads := parseList (getKV kvs "heads"),
                         valid := parseList (getKV kvs "valid") }
      IO.println (s!"edge schedule from reset: extra heads {sp.heads.map (·.toNat)}, FIFO " ++
        s!"assumed non-empty at HOST_RX pcs {sp.valid.map (·.toNat)}; +N = cycles after the " ++
        "segment's stop instruction released, gap = cycles since the previous pin write or " ++
        "the segment start")
      match analyzeProgram rom sp (nat "cap" 200000) with
      | .error e =>
        IO.println ("  cannot analyse: " ++ e)
        IO.println "FAIL (no certificate)"
        pure 1
      | .ok cert =>
        for l in schedReport rom sp cert do IO.println ("  " ++ l)
        IO.println "PASS (checkProgram = true; sound by Plumb.Timing.cert_from_reset / sched_edge)"
        pure 0
    else if kind == "sched-lean" then
      let sp : Spec := { heads := parseList (getKV kvs "heads"),
                         valid := parseList (getKV kvs "valid") }
      let some modName := getKV kvs "module" | fail "missing module"
      let some stem := getKV kvs "stem" | fail "missing stem"
      match analyzeProgram rom sp (nat "cap" 200000) with
      | .error e =>
        IO.eprintln ("cannot analyse: " ++ e)
        pure 1
      | .ok cert0 =>
        let cert := compressRuns cert0
        if !checkProgram rom sp cert then
          IO.eprintln "internal: the compressed certificate was rejected by checkProgram"
          return 1
        IO.print (certModule modName stem words sp cert)
        pure 0
    else fail s!"unknown contract kind {kind}"
  | [] => fail "missing contract kind"
