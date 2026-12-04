import LambdaHDL
import Plumb.Spec.ISA
import Plumb.Spec.Verifier

/-!
# LambdaHDL on-chip program checker (`Plumb.RTL.Verifier`)

`PlumbVerifier` is one purely combinational module, instantiated once in `PlumbCore`. The four
21-bit checker registers (`ck0_st .. ck3_st`) live in `PlumbCore`; this module computes

* `next_state`: the next checker state of the lane the host is writing (`ckStepBits`);
* `allow[k]`: lane `k` may be enabled (`ckAllowBits`): debug override, or program verified and
  PC inside the program;
* `status`: the readback byte `{verified, override, address}` of the selected lane
  (`ckStatusBits`).

Only one instruction-memory write happens per cycle, so one step circuit serves all four lanes.
Proved equal to `Plumb.Spec` in `Plumb.Proofs.VerifierProofs`.
-/

namespace Plumb.RTL

open LambdaHDL HExpr
open Plumb.Spec

/-- `ckVerified` on a packed checker state. -/
def ckVerifiedExpr (st : HExpr (.bv 21)) : HExpr .bit :=
  (bvSlice st 7 1 === litBV 0#1) &&& (bvSlice st 20 1 === litBV 1#1) &&&
    HExpr.bvUlt (litBV 0#1 ++ bvSlice st 14 6) (bvSlice st 0 7)

/-- `wordLegal`: not `CODEC 0xF`, not `WAITEVT` mode 3. -/
def wordLegalExpr (w : HExpr (.bv 16)) : HExpr .bit :=
  ~~~((bvSlice w 12 4 === litBV Op.CODEC) &&& (bvSlice w 0 4 === litBV 0xF#4)) &&&
  ~~~((bvSlice w 12 4 === litBV Op.WAITEVT) &&& (bvSlice w 10 2 === litBV 3#2))

/-- `isJump`: `JMP` or `DJNZ`. -/
def isJumpExpr (w : HExpr (.bv 16)) : HExpr .bit :=
  (bvSlice w 12 4 === litBV Op.JMP) ||| (bvSlice w 12 4 === litBV Op.DJNZ)

/-- `isJmpAlways`: `JMP` with condition 0. -/
def isJmpAlwaysExpr (w : HExpr (.bv 16)) : HExpr .bit :=
  (bvSlice w 12 4 === litBV Op.JMP) &&& (bvSlice w 10 2 === litBV 0#2)

/-- `ckStep` on a packed checker state. -/
def ckStepExpr (st : HExpr (.bv 21)) (a : HExpr (.bv 6)) (w : HExpr (.bv 16)) : HExpr (.bv 21) :=
  let b      := HExpr.mux (a === litBV 0#6) (litBV 0#21) st
  let cnt    := bvSlice b 0 7
  let addr   := bvSlice b 8 6
  let maxTgt := bvSlice b 14 6
  let tgt    := bvSlice w 0 6
  let ok     := ((litBV 0#1 ++ a) === cnt) &&& wordLegalExpr w
  let bigger := isJumpExpr w &&& HExpr.bvUlt maxTgt tgt
  let accepted :=
    HExpr.mux (isJmpAlwaysExpr w) (litBV 1#1) (litBV 0#1) ++ HExpr.mux bigger tgt maxTgt ++
      HExpr.mux bigger a addr ++ litBV 0#1 ++ (cnt + litBV 1#7)
  let rejected := bvSlice b 20 1 ++ maxTgt ++ a ++ litBV 1#1 ++ cnt
  HExpr.mux (bvSlice b 7 1 === litBV 1#1) b (HExpr.mux ok accepted rejected)

/-- `ckAllow`: debug override, or verified with the PC inside the program. -/
def ckAllowExpr (st : HExpr (.bv 21)) (pc : HExpr (.bv 6)) (bypass : HExpr .bit) : HExpr .bit :=
  bypass ||| (ckVerifiedExpr st &&& HExpr.bvUlt (litBV 0#1 ++ pc) (bvSlice st 0 7))

/-- `ckStatus`: `{verified, override, address}`. -/
def ckStatusExpr (st : HExpr (.bv 21)) (bypass : HExpr .bit) : HExpr (.bv 8) :=
  let v := ckVerifiedExpr st
  let blame := ~~~v &&& ((bvSlice st 7 1 === litBV 1#1) ||| (bvSlice st 20 1 === litBV 1#1))
  HExpr.mux v (litBV 1#1) (litBV 0#1) ++ HExpr.mux bypass (litBV 1#1) (litBV 0#1) ++
    HExpr.mux blame (bvSlice st 8 6) (bvSlice (bvSlice st 0 7 - litBV 1#7) 0 6)

/-- The checker module (`PlumbVerifier`). -/
def plumbVerifierMod : HModule :=
  let ck0 := bvRef 21 "ck0"
  let ck1 := bvRef 21 "ck1"
  let ck2 := bvRef 21 "ck2"
  let ck3 := bvRef 21 "ck3"
  let byp := bitRef "bypass"
  { name    := "PlumbVerifier"
    inputs  :=
      [ { name := "ck0", ty := .bv 21 }, { name := "ck1", ty := .bv 21 }
      , { name := "ck2", ty := .bv 21 }, { name := "ck3", ty := .bv 21 }
      , { name := "pc0", ty := .bv 6 }, { name := "pc1", ty := .bv 6 }
      , { name := "pc2", ty := .bv 6 }, { name := "pc3", ty := .bv 6 }
      , { name := "bypass", ty := .bit }
      , { name := "wlane", ty := .bv 2 }, { name := "waddr", ty := .bv 6 }
      , { name := "wword", ty := .bv 16 }, { name := "rblane", ty := .bv 2 } ]
    outputs :=
      [ { name := "next_state", ty := .bv 21
          expr := (ckStepExpr (mux4 (bvRef 2 "wlane") ck0 ck1 ck2 ck3) (bvRef 6 "waddr")
                    (bvRef 16 "wword")).opt }
      , { name := "allow", ty := .bv 4
          expr := (HExpr.mux (ckAllowExpr ck3 (bvRef 6 "pc3") byp) (litBV 1#1) (litBV 0#1) ++
                   HExpr.mux (ckAllowExpr ck2 (bvRef 6 "pc2") byp) (litBV 1#1) (litBV 0#1) ++
                   HExpr.mux (ckAllowExpr ck1 (bvRef 6 "pc1") byp) (litBV 1#1) (litBV 0#1) ++
                   HExpr.mux (ckAllowExpr ck0 (bvRef 6 "pc0") byp) (litBV 1#1) (litBV 0#1)).opt }
      , { name := "status", ty := .bv 8
          expr := (ckStatusExpr (mux4 (bvRef 2 "rblane") ck0 ck1 ck2 ck3) byp).opt } ] }

end Plumb.RTL
