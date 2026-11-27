import LambdaHDL
import Plumb.RTL.Lane
import Plumb.Spec.ISA

open LambdaHDL
open Plumb.Spec
open Plumb.RTL

/-- Smoke-test `LambdaHDL.stepModule` executing a real UART TX program (0xA5, 8N1)
    directly on `plumbLaneMod`, verifying bit-exact start + 8 LSB-first data + stop bits! -/
def main : IO Unit := do
  -- Assemble a tiny UART TX program for byte 0xA5 (1 cycle/bit):
  -- 0: SETOE pin0=1  (mask=1, val=1)
  -- 1: SETPIN pin0=1 (idle HIGH)
  -- 2: LDI r0, 0xA5
  -- 3: SETPIN pin0=0 (start bit)
  -- 4: LDI r1, 8
  -- 5: OUTBIT r0, pin0, LSB, dly=0
  -- 6: DJNZ r1, 5
  -- 7: SETPIN pin0=1 (stop bit)
  -- 8: JMP 8
  let rom : Array (BitVec 16) :=
    #[ Encode.mk Op.SETOE  0#2 0#2 0x11#8
     , Encode.mk Op.SETPIN 0#2 0#2 0x11#8
     , Encode.mk Op.LDI    0#2 0#2 0xA5#8
     , Encode.mk Op.SETPIN 0#2 0#2 0x01#8
     , Encode.mk Op.LDI    1#2 0#2 8#8
     , Encode.mk Op.OUTBIT 0#2 0#2 0x00#8
     , Encode.mk Op.DJNZ   1#2 0#2 5#8
     , Encode.mk Op.SETPIN 0#2 0#2 0x11#8
     , Encode.mk Op.JMP    0#2 0#2 8#8 ]
  let mut st := initModState 1 (fun _ => none) plumbLaneMod
  let mut txTrace : Array Nat := #[]
  for _ in [0:28] do
    let lane := unpackLane (st.regs.bvs 72 "state")
    let pcNat := lane.pc.toNat
    let inst := if pcNat < rom.size then rom[pcNat]! else 0#16
    let inEnv : HEnv :=
      HEnv.empty
        |>.setBit "soft_rst" false
        |>.setBit "en" true
        |>.setBV  "inst" inst
        |>.setBV  "in_pin" 0#4
        |>.setBV  "evt_in" 0#4
        |>.setBV  "host_rx" 0#8
        |>.setBV  "host_rx_vld" 0#1
        |>.setBV  "cresp_bits" 0#18
    let (st', _) := stepModule 1 (fun _ => none) plumbLaneMod st inEnv
    st := st'
    let lane' := unpackLane (st.regs.bvs 72 "state")
    txTrace := txTrace.push (BitVec.extractLsb' 0 1 lane'.outPin).toNat
  -- Sample start bit (idx 3), then 8 bits (on OUTBIT cycles: idx 5,7,9,11,13,15,17,19), stop bit (idx 21)
  let sampled : Array Nat :=
    #[ txTrace[3]!, txTrace[5]!, txTrace[7]!, txTrace[9]!, txTrace[11]!,
       txTrace[13]!, txTrace[15]!, txTrace[17]!, txTrace[19]!, txTrace[21]! ]
  let expected : Array Nat := #[0, 1, 0, 1, 0, 0, 1, 0, 1, 1]
  if sampled != expected then
    throw <| IO.userError s!"LambdaHDL UART TX smoke mismatch: got {sampled}, expected {expected} (trace={txTrace})"
  IO.println s!"Plumb LambdaHDL UART TX smoke test PASSED! Frame bits: {sampled}"
