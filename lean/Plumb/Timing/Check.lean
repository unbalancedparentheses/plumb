import Plumb.Timing.Abstract

/-!
# Timing contracts and the checker (`Plumb.Timing.Check`)

Two contracts, both checked by running the abstract interpreter (`seg`) and then comparing the
schedule it computes against arithmetic bounds. Everything here is executable: `make
timing-check` runs exactly these functions (compiled), and `Plumb.Timing.Results` evaluates
them in the kernel with `decide`.

## UART-style receiver (`RxContract`)

A transmitter sends frames of `1 + nData + nStop` bit cells (START low, `nData` data bits, `nStop`
STOP cells high) with a bit period `P` cycles, `pLo ≤ P ≤ pHi` (rationals). The receiver sits at
its loop head `head`, a `WAITPIN_FALL` on `pin`. The checker computes, from the release of that
wait (cycle 0):

- the cycles at which the lane issues `INBIT` on `pin` (`samples`);
- the cycle `W` at which it reaches a `WAITPIN_HI` on `pin` (re-synchronising on STOP);
- the number of cycles `L` from the release of that wait back to `head`.

and accepts if, for every `P` in range and every start phase:
- sample `k` lands in bit cell `k + 1` (data bit `k`): `(k+1)·pHi ≤ τ_k` and `τ_k + 1 ≤ (k+2)·pLo`;
- the `WAITPIN_HI` is not reached before the last data cell: `nData·pHi ≤ W`;
- the lane is back at `head` before the earliest possible START of the next back-to-back frame:
  `W + L ≤ F·pLo` and `L ≤ nStop·pLo` (where `F = 1 + nData + nStop`).

## Transmitter (`TxContract`)

From its loop head (a `HOST_RX`) with a byte in the FIFO, the pin must follow a UART frame of
exact bit length `P` cycles (`txWave`) on every cycle until the lane is back at the loop head,
and STOP must last at least `nStop·P` cycles.
-/

namespace Plumb.Timing

open Plumb.Spec Plumb.Firmware

/-- A non-negative rational `num / den`. -/
structure Q where
  num : Nat
  den : Nat
  deriving Repr, DecidableEq

/-- The abstract state that only knows `pc = head` and `delay = 0`. -/
def topState (pc : BitVec 6) : AState :=
  { pc, delay := 0#8, reg := fun _ => .top, carry := .top, out := fun _ => .top,
    oe := fun _ => .top }

/-- Is `inst` an `INBIT` on `pin`? -/
def isInbitOn (pin : BitVec 2) (inst : BitVec 16) : Bool :=
  BitVec.extractLsb' 12 4 inst == Op.INBIT && BitVec.extractLsb' 8 2 inst == pin

/-- Is `inst` a `WAITPIN` with condition `cond` on `pin`? -/
def isWaitOn (cond pin : BitVec 2) (inst : BitVec 16) : Bool :=
  BitVec.extractLsb' 12 4 inst == Op.WAITPIN && BitVec.extractLsb' 10 2 inst == cond &&
    BitVec.extractLsb' 8 2 inst == pin

/-- The cycles `τ < T` at which the trace issues `INBIT` on `pin`. -/
def sampleTimes (rom : BitVec 6 → BitVec 16) (pin : BitVec 2) (tr : List AState) (T : Nat) :
    List Nat :=
  (List.range T).filter fun τ =>
    match tr[τ]? with
    | some a => a.delay == 0#8 && isInbitOn pin (rom a.pc)
    | none => false

/-! ## Receiver -/

structure RxContract where
  pin   : BitVec 2
  head  : BitVec 6
  nData : Nat
  nStop : Nat
  pLo   : Q
  pHi   : Q
  fuel  : Nat := 1024
  deriving Repr

def RxContract.frameLen (c : RxContract) : Nat := 1 + c.nData + c.nStop

/-- The schedule of one received frame, relative to the cycle the START edge is detected. -/
structure RxTiming where
  samples : List Nat
  waitHi  : Nat
  tail    : Nat
  deriving Repr, DecidableEq

/-- Compute the receive schedule, or `none` if the program does not have the analysable shape
    `WAITPIN_FALL pin` → straight-line / counted-loop code → `WAITPIN_HI pin` → straight-line
    code → back to the head. -/
def analyzeRx (rom : BitVec 6 → BitVec 16) (c : RxContract) : Option RxTiming :=
  if isWaitOn 3#2 c.pin (rom c.head) then
    match seg rom c.head c.fuel true (topState c.head) with
    | none => none
    | some tr0 =>
      match tr0[tr0.length - 1]? with
      | none => none
      | some e0 =>
        if e0.delay == 0#8 && isWaitOn 1#2 c.pin (rom e0.pc) && e0.pc != c.head then
          match seg rom c.head c.fuel true e0 with
          | none => none
          | some tr1 =>
            match tr1[tr1.length - 1]? with
            | none => none
            | some e1 =>
              if e1.delay == 0#8 && e1.pc == c.head then
                some { samples := sampleTimes rom c.pin tr0 (tr0.length - 1)
                       waitHi := tr0.length - 1
                       tail := tr1.length - 1 }
              else none
        else none
  else none

/-- `f k x` for every element `x` at index `k` (counting from `k0`). -/
def allIdx (f : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | k, x :: xs => f k x && allIdx f (k + 1) xs

/-- The arithmetic side conditions on a receive schedule (see the module doc). -/
def RxOk (c : RxContract) (t : RxTiming) : Prop :=
  0 < c.pLo.den ∧ 0 < c.pHi.den ∧ c.pLo.den ≤ c.pLo.num ∧ 1 ≤ c.nStop ∧
  c.pLo.num * c.pHi.den ≤ c.pHi.num * c.pLo.den ∧
  1 ≤ t.tail ∧ t.samples.length = c.nData ∧
  allIdx (fun k τ => (k + 1) * c.pHi.num ≤ τ * c.pHi.den &&
                     (τ + 1) * c.pLo.den ≤ (k + 2) * c.pLo.num) 0 t.samples = true ∧
  c.nData * c.pHi.num ≤ t.waitHi * c.pHi.den ∧
  (t.waitHi + t.tail) * c.pLo.den ≤ c.frameLen * c.pLo.num ∧
  t.tail * c.pLo.den ≤ c.nStop * c.pLo.num

instance (c : RxContract) (t : RxTiming) : Decidable (RxOk c t) := by
  unfold RxOk; infer_instance

/-- **The receiver checker.** -/
def checkRx (rom : BitVec 6 → BitVec 16) (c : RxContract) : Bool :=
  match analyzeRx rom c with
  | some t => decide (RxOk c t)
  | none => false

/-! ## Transmitter -/

structure TxContract where
  pin    : BitVec 2
  head   : BitVec 6
  bitLen : Nat
  nData  : Nat
  nStop  : Nat
  fuel   : Nat := 1024
  deriving Repr

def TxContract.frameLen (c : TxContract) : Nat := 1 + c.nData + c.nStop

/-- The abstract line value on cycle `τ` of a frame whose START edge is at `t0`: idle high, START
    low, data bit `k` of the host byte, then STOP high. -/
def txWaveA (c : TxContract) (t0 τ : Nat) : ABit :=
  if τ < t0 then .const 1#1
  else
    let j := (τ - t0) / c.bitLen
    if j = 0 then .const 0#1
    else if j ≤ c.nData then .rxBit (j - 1)
    else .const 1#1

/-- The concrete line value on cycle `τ` of a frame carrying `byte`. -/
def txWave (c : TxContract) (byte : BitVec 8) (t0 τ : Nat) : BitVec 1 :=
  if τ < t0 then 1#1
  else
    let j := (τ - t0) / c.bitLen
    if j = 0 then 0#1
    else if j ≤ c.nData then BitVec.extractLsb' (j - 1) 1 byte
    else 1#1

/-- The transmitter's loop head: idle high, driven. -/
def txStart (c : TxContract) : AState :=
  { topState c.head with
    out := upd (fun _ => .top) c.pin (.const 1#1)
    oe := upd (fun _ => .top) c.pin (.const 1#1) }

/-- First cycle at which the abstract trace drives the pin low (the START edge). -/
def firstLow (pin : BitVec 2) : Nat → List AState → Option Nat
  | _, [] => none
  | k, a :: as => if a.out pin == .const 0#1 then some k else firstLow pin (k + 1) as

/-- The transmit schedule: `(t0, T)`, the START edge and the cycle the lane is back at its head. -/
def analyzeTx (rom : BitVec 6 → BitVec 16) (c : TxContract) : Option (Nat × Nat) :=
  if BitVec.extractLsb' 12 4 (rom c.head) == Op.HOST_IO &&
     BitVec.extractLsb' 8 2 (rom c.head) == 1#2 then
    match seg rom c.head c.fuel true (txStart c) with
    | none => none
    | some tr =>
      match tr[tr.length - 1]?, firstLow c.pin 0 tr with
      | some e, some t0 =>
        if e.delay == 0#8 && e.pc == c.head then some (t0, tr.length - 1) else none
      | _, _ => none
  else none

/-- The trace follows the frame on every cycle, with the pin driven. -/
def txTraceOk (c : TxContract) (t0 : Nat) : Nat → List AState → Bool
  | _, [] => true
  | τ, a :: as => a.out c.pin == txWaveA c t0 τ && a.oe c.pin == .const 1#1 && txTraceOk c t0 (τ + 1) as

/-- **The transmitter checker.** -/
def checkTx (rom : BitVec 6 → BitVec 16) (c : TxContract) : Bool :=
  match analyzeTx rom c with
  | some (t0, T) =>
    match seg rom c.head c.fuel true (txStart c) with
    | some tr => 0 < c.bitLen && t0 + c.frameLen * c.bitLen ≤ T && txTraceOk c t0 0 tr
    | none => false
  | none => false

end Plumb.Timing
