import Plumb.Spec.ISA
import Plumb.Spec.Codec

/-!
# Shipped stretch-goal firmware as Lean ROMs (`Plumb.Firmware.Stretch`)

The machine words below are exactly what `firmware/plumb_asm.py` emits for the shipped
programs in `firmware/programs/`. `scripts/verify_asm_match.py` checks that they stay equal.

`runLC` runs one lane together with the shared codec, as `stepChip` does for a lane that is the
only codec user (the shipped Ethernet and USB demos give one lane the codec at a time). The lane's
input pins and event bus are held at zero, and the host FIFO head is a fixed byte `hrx` with
valid bit `hv` for the whole run (it only changes when this lane pops it).
-/

namespace Plumb.Firmware

open Plumb.Spec

/-- `firmware/programs/eth_10baset_stream_tx.pasm`, assembled. -/
def ethStreamTxWords : List (BitVec 16) :=
  [0x5033, 0x4003, 0x1008, 0xe003, 0xe000, 0x1808, 0x1055, 0x1408, 0x2009, 0xe004, 0x9c10, 0x4023,
   0x0016, 0xe004, 0x4013, 0x9015, 0x4013, 0x0016, 0xe004, 0x4023, 0x0000, 0x1c01, 0x270d, 0x9c1a,
   0x000f, 0xa408, 0x9a2c, 0x2807, 0x9a26, 0x1c01, 0x2b0d, 0x9c23, 0x1055, 0x0007, 0x9007, 0x10d5,
   0x0007, 0x9007, 0xe00e, 0xf100, 0x9c2a, 0x902e, 0x0008, 0x9007, 0xf100, 0x9c32, 0xc008, 0x000e,
   0x5003, 0x9031, 0x000b, 0x9007]

/-- `firmware/programs/eth_10baset_stream_fcs.pasm`, assembled. -/
def ethStreamFcsWords : List (BitVec 16) :=
  [0x5003, 0x4003, 0x1804, 0xd008, 0x1c04, 0x2b0d, 0x9c0f, 0x1c03, 0x2b0d, 0x9c12, 0x1c02, 0x2b0d,
   0x9c15, 0xe00d, 0x9017, 0xe005, 0x0005, 0x9017, 0xe006, 0x0002, 0x9017, 0xe00c, 0x0000, 0x200c,
   0x1408, 0x2009, 0x9c20, 0x4013, 0x5033, 0x0016, 0x4023, 0x9025, 0x4023, 0x5033, 0x0016, 0x4013,
   0x0000, 0x1c01, 0x270d, 0x9c2a, 0x0010, 0xa419, 0x0003, 0xa804, 0x0012, 0x4013, 0x0078, 0x4003,
   0x9000]

/-- `firmware/programs/usb_ls_hid8_tx.pasm` (33 cycles per bit), assembled. -/
def usbHid8TxWords : List (BitVec 16) :=
  [0xd003, 0xd800, 0x2c07, 0x5033, 0xe000, 0x1880, 0x1410, 0x10d2, 0x9b0c, 0x1408, 0x100a, 0x000c,
   0x2009, 0x280b, 0xe004, 0x9c12, 0x4013, 0x9014, 0x4023, 0x0000, 0x2c09, 0x9c35, 0x000a, 0xa40b,
   0x9a38, 0x2807, 0x9a2e, 0x2200, 0x1408, 0x38f8, 0x9a2a, 0x2807, 0x9a27, 0x3803, 0x9a25, 0x1800,
   0x900c, 0xf900, 0x900c, 0x184b, 0x0001, 0x900c, 0x0002, 0xe000, 0xe008, 0x900c, 0x0003, 0xe805,
   0x280c, 0xe006, 0x200c, 0x1410, 0x900c, 0x0019, 0xe008, 0x900f, 0x000f, 0x4003, 0x0040, 0x4023,
   0x001f, 0x5003, 0xc004, 0x9000]

/-- A ROM as the lane sees it: word at `pc`, zero past the end (as in an IMEM loaded from 0). -/
def romOf (ws : List (BitVec 16)) (pc : BitVec 6) : BitVec 16 := ws.getD pc.toNat 0#16

/-- One lane plus the shared codec. -/
structure LC where
  lane  : LaneState
  codec : CodecState

/-- One clock cycle of a lane that is the only user of the shared codec (as in `stepChip`). -/
def stepLC (rom : BitVec 6 → BitVec 16) (hrx : BitVec 8) (hv : BitVec 1) (x : LC) : LC :=
  let inst := rom x.lane.pc
  let req := laneCodecReq true x.lane inst
  let r := stepCodec req.1 x.codec req.2.1 req.2.2.1 req.2.2.2
  ⟨stepLane true x.lane inst 0#4 0#4 hrx hv r.2, r.1⟩

/-- Run `n` cycles. -/
def runLC (rom : BitVec 6 → BitVec 16) (hrx : BitVec 8) (hv : BitVec 1) : Nat → LC → LC
  | 0, x => x
  | n + 1, x => runLC rom hrx hv n (stepLC rom hrx hv x)

theorem runLC_add (rom : BitVec 6 → BitVec 16) (hrx : BitVec 8) (hv : BitVec 1) (n m : Nat)
    (x : LC) : runLC rom hrx hv (n + m) x = runLC rom hrx hv m (runLC rom hrx hv n x) := by
  induction n generalizing x with
  | zero => simp [runLC]
  | succ n ih => rw [Nat.succ_add]; exact ih _

/-- The two line pins (bit 0 and bit 1 of the lane's output pins). -/
def pins2 (x : LC) : BitVec 2 := BitVec.extractLsb' 0 2 x.lane.outPin

end Plumb.Firmware
