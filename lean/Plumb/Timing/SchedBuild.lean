import Plumb.Timing.Sched
import Std.Data.HashMap

/-!
# Building edge-schedule certificates (`Plumb.Timing.SchedBuild`)

Unverified and executable: `buildCert` explores a program's abstract state graph from reset and
labels it with cycle intervals. Its output is only trusted after `checkCert` / `checkProgram`
(`Plumb.Timing.Sched`) accepts it; `analyzeProgram` does both. Run by `lake exe plumb-timing sched`
(`make timing-check`).

* **Exploration.** Nodes are abstract states with a segment tag. Two states with the same tag,
  `pc`, `delay` and registers are merged into one node by joining their carry, pins and enables
  (a field becomes unknown where they differ). Registers are kept apart, so loop counters stay
  exact; a register the analysis cannot know makes a branch on it fork both ways.
* **Intervals.** On the edges out of non-stop nodes the segment clock advances by one, so those
  edges must form an acyclic graph (Kahn's algorithm); a cycle is a loop whose trip count the
  analysis does not know, and the program is rejected with the addresses of the loop. Edges out
  of a stop node reset the clock to 1. `[lo, hi]` and `[glo, ghi]` are the shortest and longest
  path values.
-/

namespace Plumb.Timing

open Plumb.Spec Plumb.Firmware

/-! ## Joins and keys -/

instance : Inhabited AState := ⟨resetA⟩

def AVal.join (x y : AVal) : AVal := if x = y then x else .top
def ABit.join (x y : ABit) : ABit := if x = y then x else .top

/-- An abstract state with every field evaluated (a strict record). `AState`'s fields are
    functions; states derived from states by `upd` would otherwise nest closures without bound. -/
structure FState where
  pc : BitVec 6
  delay : BitVec 8
  r0 : AVal
  r1 : AVal
  r2 : AVal
  r3 : AVal
  c : ABit
  o0 : ABit
  o1 : ABit
  o2 : ABit
  o3 : ABit
  e0 : ABit
  e1 : ABit
  e2 : ABit
  e3 : ABit

def sel4 {α : Type} (x0 x1 x2 x3 : α) (j : BitVec 2) : α :=
  if j == 0#2 then x0 else if j == 1#2 then x1 else if j == 2#2 then x2 else x3

def FState.toA (f : FState) : AState :=
  { pc := f.pc, delay := f.delay, reg := sel4 f.r0 f.r1 f.r2 f.r3, carry := f.c,
    out := sel4 f.o0 f.o1 f.o2 f.o3, oe := sel4 f.e0 f.e1 f.e2 f.e3 }

def FState.ofA (a : AState) : FState :=
  ⟨a.pc, a.delay, a.reg 0#2, a.reg 1#2, a.reg 2#2, a.reg 3#2, a.carry, a.out 0#2, a.out 1#2,
   a.out 2#2, a.out 3#2, a.oe 0#2, a.oe 1#2, a.oe 2#2, a.oe 3#2⟩

/-- The same abstract state, with flat closures. -/
def AState.norm (a : AState) : AState := (FState.ofA a).toA

def AState.join (a b : AState) : AState :=
  AState.norm { a with reg := fun j => (a.reg j).join (b.reg j), carry := a.carry.join b.carry,
                       out := fun j => (a.out j).join (b.out j), oe := fun j => (a.oe j).join (b.oe j) }

def avN : AVal → Nat
  | .const v => v.toNat
  | .rx k => 256 + k
  | .top => 1000

def tagN : Option (BitVec 6) → Nat
  | some p => p.toNat
  | none => 64

def keyOf (a : AState) (tag : Option (BitVec 6)) : List Nat :=
  [tagN tag, a.pc.toNat, a.delay.toNat, avN (a.reg 0#2), avN (a.reg 1#2), avN (a.reg 2#2),
   avN (a.reg 3#2)]

def stopIssue (rom : BitVec 6 → BitVec 16) (sp : Spec) (a : AState) : Bool :=
  a.delay == 0#8 && isStop rom sp a.pc

def writeIssue (rom : BitVec 6 → BitVec 16) (a : AState) : Bool :=
  a.delay == 0#8 && isWrite (rom a.pc)

def tagAfter (rom : BitVec 6 → BitVec 16) (sp : Spec) (a : AState) (tag : Option (BitVec 6)) :
    Option (BitVec 6) :=
  if stopIssue rom sp a then some a.pc else tag

def hex4w (w : BitVec 16) : String :=
  let s := String.ofList (Nat.toDigits 16 w.toNat)
  String.ofList (List.replicate (4 - s.length) '0') ++ s

/-! ## Exploration -/

structure BState where
  nodes : Array (AState × Option (BitVec 6))
  index : Std.HashMap (List Nat) Nat
  work  : List Nat

def BState.insert (b : BState) (a : AState) (tag : Option (BitVec 6)) : BState :=
  let k := keyOf a tag
  match b with
  | ⟨nodes, index, work⟩ =>
    match index[k]? with
    | some j =>
      let old := nodes[j]!.1
      let nw := old.join a
      if ALe nw old then ⟨nodes, index, work⟩
      else ⟨nodes.set! j (nw, tag), index, j :: work⟩
    | none =>
      let n := nodes.size
      ⟨nodes.push (a.norm, tag), index.insert k n, n :: work⟩

def cannotFollow (rom : BitVec 6 → BitVec 16) (a : AState) : String :=
  s!"cannot follow pc {a.pc.toNat} (word {hex4w (rom a.pc)}): WAITR on a register whose value \
    the analysis does not know (a data-dependent delay)"

def explore (rom : BitVec 6 → BitVec 16) (sp : Spec) (cap : Nat) :
    Nat → BState → Except String BState
  | 0, _ => .error "exploration did not finish (fuel)"
  | fuel + 1, b =>
    match b.work with
    | [] => .ok b
    | i :: rest =>
      let (a, tag) := b.nodes[i]!
      match asucc rom sp.valid a with
      | none => .error (cannotFollow rom a)
      | some l =>
        let tag' := tagAfter rom sp a tag
        let b' := l.foldl (fun (b : BState) a' => b.insert a' tag') { b with work := rest }
        if b'.nodes.size > cap then
          .error s!"more than {cap} abstract states: the program's state space is too large \
            for this analysis"
        else explore rom sp cap fuel b'

/-! ## Edges, reachability and intervals -/

/-- Successor indices of every node (in the explored numbering). -/
def edgesOf (rom : BitVec 6 → BitVec 16) (sp : Spec) (b : BState) :
    Except String (Array (List Nat)) := do
  let mut out : Array (List Nat) := #[]
  for (a, tag) in b.nodes do
    match asucc rom sp.valid a with
    | none => throw (cannotFollow rom a)
    | some l =>
      let tag' := tagAfter rom sp a tag
      let mut js : List Nat := []
      for a' in l do
        match b.index[keyOf a' tag']? with
        | some j => js := js ++ [j]
        | none => throw "internal: successor missing after exploration"
      out := out.push js
  return out

/-- Nodes reachable from node 0, in discovery order. -/
def reachable (succ : Array (List Nat)) : Array Nat := Id.run do
  let mut seen : Array Bool := Array.replicate succ.size false
  let mut order : Array Nat := #[]
  let mut stack : List Nat := [0]
  seen := seen.set! 0 true
  let mut fuel := succ.size + 1
  while fuel > 0 do
    match stack with
    | [] => fuel := 0
    | u :: rest =>
      stack := rest
      order := order.push u
      for v in succ[u]! do
        if !seen[v]! then
          seen := seen.set! v true
          stack := v :: stack
      fuel := fuel + 0
  return order

structure Clk where
  lo  : Nat
  hi  : Nat
  glo : Nat
  ghi : Nat
  deriving Inhabited

def Clk.merge : Option Clk → Clk → Option Clk
  | none, c => some c
  | some a, c => some ⟨min a.lo c.lo, max a.hi c.hi, min a.glo c.glo, max a.ghi c.ghi⟩

/-- The pcs on cycles among the nodes Kahn's algorithm could not order: drop, until nothing
    changes, every left node with no timed successor that is left. -/
def cyclePcs (sts : Array AState) (timed : Array Bool) (succ : Array (List Nat))
    (left0 : Array Bool) : List Nat := Id.run do
  let mut left := left0
  let mut changed := true
  let mut fuel := sts.size + 1
  while changed && fuel > 0 do
    changed := false
    fuel := fuel - 1
    for u in [0:sts.size] do
      if left[u]! && !(timed[u]! && succ[u]!.any (fun v => left[v]!)) then
        left := left.set! u false
        changed := true
  return (((List.range sts.size).filter (fun i => left[i]!)).map (fun i => sts[i]!.pc.toNat)
    |>.eraseDups |>.mergeSort)

/-- Interval labels by Kahn's algorithm over the clock-advancing edges. -/
def clocks (rom : BitVec 6 → BitVec 16) (sp : Spec) (sts : Array AState)
    (succ : Array (List Nat)) : Except String (Array Clk) := do
  let n := sts.size
  let isStopN := sts.map (stopIssue rom sp)
  let mut indeg : Array Nat := Array.replicate n 0
  let mut cl : Array (Option Clk) := Array.replicate n none
  cl := cl.set! 0 (Clk.merge none ⟨0, 0, 0, 0⟩)
  for u in [0:n] do
    for v in succ[u]! do
      if isStopN[u]! then cl := cl.set! v (Clk.merge cl[v]! ⟨1, 1, 1, 1⟩)
      else indeg := indeg.set! v (indeg[v]! + 1)
  let mut queue : Array Nat := #[]
  for u in [0:n] do
    if indeg[u]! == 0 then queue := queue.push u
  let mut qi := 0
  while qi < queue.size do
    let u := queue[qi]!
    qi := qi + 1
    if !isStopN[u]! then
      match cl[u]! with
      | none => throw "internal: node without a clock"
      | some c =>
        let w := writeIssue rom sts[u]!
        let c' : Clk := ⟨c.lo + 1, c.hi + 1, if w then 1 else c.glo + 1, if w then 1 else c.ghi + 1⟩
        for v in succ[u]! do
          cl := cl.set! v (Clk.merge cl[v]! c')
          indeg := indeg.set! v (indeg[v]! - 1)
          if indeg[v]! == 0 then queue := queue.push v
  if queue.size < n then
    let left := indeg.map (fun d => decide (d > 0))
    throw s!"a loop through pcs {cyclePcs sts (isStopN.map (!·)) succ left} never passes a wait, a HOST_RX or a listed \
      head, and the analysis cannot bound its trip count: it depends on a value it does not know \
      (a data-dependent loop)"
  let mut out : Array Clk := #[]
  for c in cl do
    match c with
    | some c => out := out.push c
    | none => throw "internal: unreachable node"
  return out

/-- **Build a certificate** for `rom` from reset. -/
def buildCert (rom : BitVec 6 → BitVec 16) (sp : Spec) (cap : Nat := 200000) :
    Except String (Array Node) := do
  let b0 : BState := { nodes := #[(resetA, none)], index := Std.HashMap.emptyWithCapacity 1024, work := [0] }
  let b0 := { b0 with index := b0.index.insert (keyOf resetA none) 0 }
  let b ← explore rom sp cap 100000000 b0
  let succ ← edgesOf rom sp b
  let order := reachable succ
  -- renumber: old index → new index
  let mut ren : Array Nat := Array.replicate succ.size 0
  for k in [0:order.size] do
    ren := ren.set! order[k]! k
  let sts := order.map (fun u => b.nodes[u]!.1)
  let tags := order.map (fun u => b.nodes[u]!.2)
  let succ' := order.map (fun u => succ[u]!.map (fun v => ren[v]!))
  let cl ← clocks rom sp sts succ'
  let mut cert : Array Node := #[]
  for k in [0:sts.size] do
    let c := cl[k]!
    cert := cert.push { st := sts[k]!, tag := tags[k]!, lo := c.lo, hi := c.hi, glo := c.glo,
                        ghi := c.ghi, succ := succ'[k]! }
  return cert

/-- Build, then check with the verified checker. `ok` only if `checkProgram` accepts. -/
def analyzeProgram (rom : BitVec 6 → BitVec 16) (sp : Spec) (cap : Nat := 200000) :
    Except String (Array Node) := do
  let cert ← buildCert rom sp cap
  if checkProgram rom sp cert then return cert
  else throw "internal: the certificate was rejected by checkProgram"

/-- Merge chains of pending-delay nodes into run nodes (`Node.run`): a node with a pending delay
    whose only successor `w` has a pending delay, no other predecessor, and the next cycle's
    intervals, absorbs `w`. Shrinks the certificate by up to the delay lengths, for the kernel
    (`SchedKernel`); `checkProgram` still decides whether the result is closed. -/
instance : Inhabited Node := ⟨{ st := resetA, tag := none, lo := 0, hi := 0, glo := 0, ghi := 0, succ := [] }⟩

def compressRuns (cert : Array Node) : Array Node := Id.run do
  let n := cert.size
  let mut indeg : Array Nat := Array.replicate n 0
  for c in cert do
    for j in c.succ do
      if j < n then indeg := indeg.set! j (indeg[j]! + 1)
  -- `next u = some w`: `w` continues `u`'s run
  let next (u : Nat) : Option Nat :=
    let c := cert[u]!
    match c.succ with
    | [w] =>
      let d := cert[w]!
      if w != u && w != 0 && indeg[w]! == 1 && c.st.delay != 0#8 && d.st.delay != 0#8 &&
          d.st.delay.toNat + 1 == c.st.delay.toNat && d.st.pc == c.st.pc && d.tag == c.tag &&
          d.lo == c.lo + 1 && d.hi == c.hi + 1 && d.glo == c.glo + 1 && d.ghi == c.ghi + 1 &&
          d.run == 0 && c.run == 0
      then some w else none
    | _ => none
  let mut member : Array Bool := Array.replicate n false
  for u in [0:n] do
    match next u with
    | some w => member := member.set! w true
    | none => pure ()
  -- new numbering of the run heads
  let mut ren : Array Nat := Array.replicate n 0
  let mut k := 0
  for u in [0:n] do
    if !member[u]! then
      ren := ren.set! u k
      k := k + 1
  let mut out : Array Node := #[]
  for u in [0:n] do
    if !member[u]! then
      -- follow the run
      let mut last := u
      let mut r := 0
      let mut fuel := 256
      while fuel > 0 do
        fuel := fuel - 1
        match next last with
        | some w => last := w; r := r + 1
        | none => fuel := 0
      let c := cert[u]!
      out := out.push { c with run := r, succ := cert[last]!.succ.map (fun j => ren[j]!) }
  return out

end Plumb.Timing
