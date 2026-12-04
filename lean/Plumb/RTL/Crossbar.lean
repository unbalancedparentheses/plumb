import LambdaHDL
import Plumb.Spec.Crossbar

/-!
# LambdaHDL Pin Crossbar & Inter-Lane Event Crossbar (`Plumb.RTL.Crossbar`)

Clean-sheet deeply-embedded `LambdaHDL` modules:
- `PlumbPinXbar` (`route16Expr`): 16×16 configurable pin multiplexer (`BitVec 64` select)
- `PlumbEventXbar` (`eventXbarExpr`): 4-channel inter-lane OR event crossbar
-/

namespace Plumb.RTL

open LambdaHDL HExpr

/-- Reference 16-to-1 single-bit multiplexer: a first-match comparison chain (the original
    `PlumbPinXbar` mux; `mux16Expr` is proved equal to it). -/
def mux16ExprChain (bits : HExpr (.bv 16)) (sel : HExpr (.bv 4)) : HExpr (.bv 1) :=
  priorityMux
    [ (sel === .litBV 0x0#4, .bvSlice bits 0  1)
    , (sel === .litBV 0x1#4, .bvSlice bits 1  1)
    , (sel === .litBV 0x2#4, .bvSlice bits 2  1)
    , (sel === .litBV 0x3#4, .bvSlice bits 3  1)
    , (sel === .litBV 0x4#4, .bvSlice bits 4  1)
    , (sel === .litBV 0x5#4, .bvSlice bits 5  1)
    , (sel === .litBV 0x6#4, .bvSlice bits 6  1)
    , (sel === .litBV 0x7#4, .bvSlice bits 7  1)
    , (sel === .litBV 0x8#4, .bvSlice bits 8  1)
    , (sel === .litBV 0x9#4, .bvSlice bits 9  1)
    , (sel === .litBV 0xA#4, .bvSlice bits 10 1)
    , (sel === .litBV 0xB#4, .bvSlice bits 11 1)
    , (sel === .litBV 0xC#4, .bvSlice bits 12 1)
    , (sel === .litBV 0xD#4, .bvSlice bits 13 1)
    , (sel === .litBV 0xE#4, .bvSlice bits 14 1)
    ] (.bvSlice bits 15 1)

/-- 16-to-1 single-bit multiplexer as a balanced tree of binary muxes on the four select bits
    (`HExpr.indexedMux`). Equal to `mux16ExprChain` (`mux16Expr_eq_chain`), about half the area. -/
def mux16Expr (bits : HExpr (.bv 16)) (sel : HExpr (.bv 4)) : HExpr (.bv 1) :=
  indexedMux sel fun i => .bvSlice bits i.toNat 1

/-- Full 16×16 Pin Crossbar in `LambdaHDL` `HExpr`. -/
def route16Expr (src : HExpr (.bv 16)) (sel64 : HExpr (.bv 64)) : HExpr (.bv 16) :=
  let b0  := mux16Expr src (.bvSlice sel64 0  4)
  let b1  := mux16Expr src (.bvSlice sel64 4  4)
  let b2  := mux16Expr src (.bvSlice sel64 8  4)
  let b3  := mux16Expr src (.bvSlice sel64 12 4)
  let b4  := mux16Expr src (.bvSlice sel64 16 4)
  let b5  := mux16Expr src (.bvSlice sel64 20 4)
  let b6  := mux16Expr src (.bvSlice sel64 24 4)
  let b7  := mux16Expr src (.bvSlice sel64 28 4)
  let b8  := mux16Expr src (.bvSlice sel64 32 4)
  let b9  := mux16Expr src (.bvSlice sel64 36 4)
  let b10 := mux16Expr src (.bvSlice sel64 40 4)
  let b11 := mux16Expr src (.bvSlice sel64 44 4)
  let b12 := mux16Expr src (.bvSlice sel64 48 4)
  let b13 := mux16Expr src (.bvSlice sel64 52 4)
  let b14 := mux16Expr src (.bvSlice sel64 56 4)
  let b15 := mux16Expr src (.bvSlice sel64 60 4)
  b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 ++
  b7  ++ b6  ++ b5  ++ b4  ++ b3  ++ b2  ++ b1 ++ b0

/-- 4-channel inter-lane Event Crossbar in `LambdaHDL` `HExpr`. -/
def eventXbarExpr (e0 e1 e2 e3 : HExpr (.bv 4)) : HExpr (.bv 4) :=
  e0 ||| e1 ||| e2 ||| e3

/-- Synthesizable `LambdaHDL` 16×16 Pin Crossbar module (`PlumbPinXbar`). -/
def plumbPinXbarMod : HModule :=
  { name    := "PlumbPinXbar"
    inputs  := [ { name := "src", ty := .bv 16 }, { name := "sel64", ty := .bv 64 } ]
    outputs := [ { name := "out", ty := .bv 16, expr := route16Expr (bvRef 16 "src") (bvRef 64 "sel64") } ] }

/-- Synthesizable `LambdaHDL` 4-channel Event Crossbar module (`PlumbEventXbar`). -/
def plumbEventXbarMod : HModule :=
  { name    := "PlumbEventXbar"
    inputs  :=
      [ { name := "e0", ty := .bv 4 }, { name := "e1", ty := .bv 4 }
      , { name := "e2", ty := .bv 4 }, { name := "e3", ty := .bv 4 } ]
    outputs :=
      [ { name := "out", ty := .bv 4
          expr := eventXbarExpr (bvRef 4 "e0") (bvRef 4 "e1") (bvRef 4 "e2") (bvRef 4 "e3") } ] }

end Plumb.RTL
