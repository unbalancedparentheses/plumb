/-!
# Plumb Pin Crossbar & Inter-Lane Event Crossbar Specification (`Plumb.Spec.Crossbar`)

- **Pin Crossbar:** Any of 16 logical lane inputs can read any of 16 physical input pins
  (`{uio_in[7:0], ui_in[7:0]}`); any of 16 physical output pins (`{uio_out[7:0], uo_out[7:0]}`
  plus `uio_oe[7:0]`) can be driven by any of 16 logical lane outputs (`4 lanes × 4 pins`).
- **Event Crossbar:** 4-channel inter-lane broadcast event bus (`evtBus = evt0 | evt1 | evt2 | evt3`).
-/

namespace Plumb.Spec

/-- Extract bit `sel ∈ 0..15` from a 16-bit vector. -/
def mux16 (bits : BitVec 16) (sel : BitVec 4) : BitVec 1 :=
  BitVec.extractLsb' 0 1 (bits >>> sel.toNat)

/-- Route a 16-bit source bus through 16 independent 4-bit selectors (packed as 64 bits). -/
def route16 (src : BitVec 16) (sel64 : BitVec 64) : BitVec 16 :=
  let b0  := mux16 src (BitVec.extractLsb' 0  4 sel64)
  let b1  := mux16 src (BitVec.extractLsb' 4  4 sel64)
  let b2  := mux16 src (BitVec.extractLsb' 8  4 sel64)
  let b3  := mux16 src (BitVec.extractLsb' 12 4 sel64)
  let b4  := mux16 src (BitVec.extractLsb' 16 4 sel64)
  let b5  := mux16 src (BitVec.extractLsb' 20 4 sel64)
  let b6  := mux16 src (BitVec.extractLsb' 24 4 sel64)
  let b7  := mux16 src (BitVec.extractLsb' 28 4 sel64)
  let b8  := mux16 src (BitVec.extractLsb' 32 4 sel64)
  let b9  := mux16 src (BitVec.extractLsb' 36 4 sel64)
  let b10 := mux16 src (BitVec.extractLsb' 40 4 sel64)
  let b11 := mux16 src (BitVec.extractLsb' 44 4 sel64)
  let b12 := mux16 src (BitVec.extractLsb' 48 4 sel64)
  let b13 := mux16 src (BitVec.extractLsb' 52 4 sel64)
  let b14 := mux16 src (BitVec.extractLsb' 56 4 sel64)
  let b15 := mux16 src (BitVec.extractLsb' 60 4 sel64)
  b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 ++
  b7  ++ b6  ++ b5  ++ b4  ++ b3  ++ b2  ++ b1 ++ b0

/-- Default identity crossbar configuration: channel `k` selects source `k` (`0xFEDCBA9876543210`). -/
def identitySel64 : BitVec 64 := 0xFEDCBA9876543210#64

/-- Update one 4-bit entry `idx ∈ 0..15` inside a packed 64-bit selector table. -/
def setSel64 (sel64 : BitVec 64) (idx : BitVec 4) (val : BitVec 4) : BitVec 64 :=
  let shift := idx.toNat * 4
  let mask : BitVec 64 := ~~~((0xF#64) <<< shift)
  (sel64 &&& mask) ||| ((BitVec.zeroExtend 64 val) <<< shift)

/-- 4-lane inter-lane event crossbar: bitwise OR across all 4 lanes' 4-bit event pulses. -/
def eventXbar (e0 e1 e2 e3 : BitVec 4) : BitVec 4 :=
  e0 ||| e1 ||| e2 ||| e3

end Plumb.Spec
