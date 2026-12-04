import Std.Tactic.BVDecide
import LambdaHDL
import Plumb.Spec.System
import Plumb.RTL.System
import Plumb.Proofs.CrossbarProofs
import Plumb.Proofs.CodecProofs
import Plumb.Proofs.FifoProofs
import Plumb.Proofs.LaneProofs
import Plumb.Proofs.SystemProofs
import Plumb.Spec.SystemEth
import Plumb.Proofs.EthTxProofs
import Plumb.Proofs.VerifierProofs

namespace Plumb.Proofs.Chip

open LambdaHDL
open Plumb.Spec
open Plumb.RTL

/-! ## Expression-level facts in the form the hierarchy needs -/

theorem rxFifoStepExpr_eval (env : HEnv) (st : HExpr (.bv 39)) (push : HExpr .bit)
    (pd : HExpr (.bv 8)) (pop : HExpr .bit) :
    (rxFifoStepExpr st push pd pop).opt.eval env =
      stepRxFifoBits (st.eval env) (push.eval env) (pd.eval env) (pop.eval env) := by
  rw [LambdaHDL.Proofs.eval_opt]
  simp only [rxFifoStepExpr, packFifoExpr, eval_mux4_chain,
             Complement.complement, HAnd.hAnd, HOr.hOr, AndOp.and, OrOp.or,
             HAdd.hAdd, HSub.hSub, Add.add, Sub.sub,
             HExpr.eval, stepRxFifoBits, stepRxFifo, unpackRxFifo, packRxFifo,
             rxFifoHead, rxFifoValid, bne]
  rfl

theorem laneStepExpr_eval (env : HEnv) (en : HExpr .bit) (s : HExpr (.bv 72)) (i : HExpr (.bv 16))
    (p e : HExpr (.bv 4)) (h : HExpr (.bv 8)) (hv : HExpr (.bv 1)) (c : HExpr (.bv 18)) :
    (laneStepExpr en s i p e h hv c).eval env =
      stepLaneBits (en.eval env) (s.eval env) (i.eval env) (p.eval env) (e.eval env)
        (h.eval env) (hv.eval env) (c.eval env) := by
  rw [← LambdaHDL.Proofs.eval_opt]; exact laneStepExpr_eq_spec env en s i p e h hv c

theorem codecStepExpr_eval (env : HEnv) (v : HExpr .bit) (s : HExpr (.bv 80)) (c : HExpr (.bv 4))
    (d : HExpr (.bv 8)) (b : HExpr (.bv 1)) :
    (codecStepExpr v s c d b).eval env =
      stepCodecBits (v.eval env) (s.eval env) (c.eval env) (d.eval env) (b.eval env) := by
  rw [← LambdaHDL.Proofs.eval_opt]; exact codecStepExpr_eq_spec env v s c d b

theorem route16Expr_eval (env : HEnv) (src : HExpr (.bv 16)) (sel : HExpr (.bv 64)) :
    (route16Expr src sel).eval env = route16 (src.eval env) (sel.eval env) := by
  rw [← LambdaHDL.Proofs.eval_opt]; exact route16Expr_eq_spec env src sel

theorem eventXbarExpr_eval (env : HEnv) (a b c d : HExpr (.bv 4)) :
    (eventXbarExpr a b c d).eval env = eventXbar (a.eval env) (b.eval env) (c.eval env) (d.eval env) := by
  rw [← LambdaHDL.Proofs.eval_opt]; exact eventXbarExpr_eq_spec env a b c d

/-- `mux4` with a 2-bit select, as `eval_mux4_chain` evaluates it. -/
def sel4 {α : Type} (s : BitVec 2) (a b c d : α) : α :=
  if s == 0#2 then a else if s == 1#2 then b else if s == 2#2 then c else d

/-- The `allow` output of `PlumbVerifier` on packed inputs. -/
def allowBits (c0 c1 c2 c3 : BitVec 21) (p0 p1 p2 p3 : BitVec 6) (b : Bool) : BitVec 4 :=
  (if ckAllowBits c3 p3 b then 1#1 else 0#1) ++ ((if ckAllowBits c2 p2 b then 1#1 else 0#1) ++
  ((if ckAllowBits c1 p1 b then 1#1 else 0#1) ++ (if ckAllowBits c0 p0 b then 1#1 else 0#1)))

/-! ## `stepModule` split into named pieces

`readEnvOf` is word-for-word steps 1–6 of `LambdaHDL.stepModule`: the environment that rules,
outputs and memory writes are evaluated against. The three lemmas below are definitional. -/

/-- One combinational settling round of `LambdaHDL.stepModule` (wires, `combLUT` reads, children). -/
def roundOf (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule) (st : ModState)
    (envIn : HEnv) : List (String × ModState) × HEnv :=
  let env2 := m.wires.foldl (fun env w =>
    env.setVal (t := w.ty) w.name (w.expr.eval env)) envIn
  let env3 := m.mems.foldl (fun env mem =>
    match mem.kind with
    | .combLUT =>
      let depth := 2 ^ mem.addrWidth
      let rAddr := (mem.rAddr.eval env).toNat % depth
      let rVal  := (st.mems mem.name).data rAddr
      let envA := env.setBV (w := mem.dataWidth) (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth rVal)
      mem.extraReads.foldl (fun e rp =>
        let ra := (rp.rAddr.eval env).toNat % depth
        let rv := (st.mems mem.name).data ra
        e.setBV (w := mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata" (BitVec.ofNat mem.dataWidth rv)) envA
    | .syncBRAM => env) env2
  match fuel with
  | 0 => (st.children, env3)
  | fuel' + 1 =>
    m.submods.foldl (fun (acc : List (String × ModState) × HEnv) (sub : SubModInst) =>
      let (accC, env) := acc
      match lookupMod sub.moduleName with
      | some cm =>
        let childIn := sub.inWires.foldl (fun (cenv : HEnv) (iw : SubInputWire) =>
          cenv.setVal (t := iw.ty) iw.portName (iw.expr.eval env)) HEnv.empty
        let childSt := st.getChild sub.instName
        let (nextChildSt, childOut) := stepModule fuel' lookupMod cm childSt childIn
        let env' := sub.outPorts.foldl (fun (e : HEnv) (op : PortDecl) =>
          e.setVal (t := op.ty) (sub.instName ++ "_" ++ op.name) (childOut.lookup op.ty op.name)) env
        (accC ++ [(sub.instName, nextChildSt)], env')
      | none => (accC, env)) ([], env3)

def readEnvOf (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv) : HEnv :=
  let env0 := m.inputs.foldl (fun env p =>
    env.setVal (t := p.ty) p.name (inEnv.lookup p.ty p.name)) st.regs
  let env1 := m.mems.foldl (fun env mem =>
    match mem.kind with
    | .syncBRAM =>
      let rt := st.mems mem.name
      let envA := env.setBV (w := mem.dataWidth) (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth rt.syncLatch)
      mem.extraReads.foldl (fun e rp =>
        e.setBV (w := mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata"
          (BitVec.ofNat mem.dataWidth (getExtraLatch rt rp.suffix))) envA
    | .combLUT => env) env0
  let envS := Nat.repeat (fun e => (roundOf fuel lookupMod m st e).2) (combPortCount m) env1
  let (_, env4) : List (String × ModState) × HEnv := roundOf fuel lookupMod m st envS
  m.wires.foldl (fun (env : HEnv) (w : WireDecl) =>
    env.setVal (t := w.ty) w.name (w.expr.eval env)) env4

theorem stepModule_regs (fuel : Nat) (lk : String → Option HModule) (m : HModule) (st : ModState)
    (inEnv : HEnv) :
    (stepModule fuel lk m st inEnv).1.regs =
      m.rules.foldl (stepRule (readEnvOf fuel lk m st inEnv)) st.regs := by
  cases fuel <;> rfl

theorem stepModule_out (fuel : Nat) (lk : String → Option HModule) (m : HModule) (st : ModState)
    (inEnv : HEnv) :
    (stepModule fuel lk m st inEnv).2 =
      m.outputs.foldl (fun (env : HEnv) (o : OutAssign) =>
        env.setVal (t := o.ty) o.name (o.expr.eval (readEnvOf fuel lk m st inEnv))) HEnv.empty := by
  cases fuel <;> rfl

/-- The read environment of a module with no memories and no submodules: inputs over registers,
    then the wire sweep twice (one settling round plus the final pass). -/
def leafR (m : HModule) (st : ModState) (inEnv : HEnv) : HEnv :=
  let ws : HEnv → HEnv := fun E =>
    m.wires.foldl (fun env w => env.setVal (t := w.ty) w.name (w.expr.eval env)) E
  ws (ws (m.inputs.foldl (fun env p => env.setVal (t := p.ty) p.name (inEnv.lookup p.ty p.name)) st.regs))

theorem stepModule_leaf_out (fuel : Nat) (lk : String → Option HModule) (m : HModule) (st : ModState)
    (inEnv : HEnv) (hmem : m.mems = []) (hsub : m.submods = []) :
    (stepModule fuel lk m st inEnv).2 =
      m.outputs.foldl (fun (env : HEnv) (o : OutAssign) =>
        env.setVal (t := o.ty) o.name (o.expr.eval (leafR m st inEnv))) HEnv.empty := by
  rw [stepModule_out]
  congr 1
  funext env o
  congr 2
  cases fuel <;> simp only [readEnvOf, roundOf, leafR, hmem, hsub, combPortCount, List.map_nil, List.sum_nil,
    Nat.add_zero, Nat.repeat, List.foldl_nil]

/-! ## Submodules: one `stepModule` call returns the spec function of the child's inputs -/

theorem lane_child (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbLaneStepMod cst cin).2.bvs 72 "next_state" =
      stepLaneBits (cin.bits "en") (cin.bvs 72 "state_in") (cin.bvs 16 "inst")
        (cin.bvs 4 "in_pin") (cin.bvs 4 "evt_in") (cin.bvs 8 "host_rx")
        (cin.bvs 1 "host_rx_vld") (cin.bvs 18 "cresp_bits") := by
  rw [stepModule_leaf_out _ _ _ _ _ rfl rfl]
  simp [leafR, plumbLaneStepMod, laneStepExpr_eval, HEnv.setVal, HEnv.setBV, HEnv.setBit,
    HEnv.lookup, HExpr.eval]

theorem codec_child_next (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbCodecStepMod cst cin).2.bvs 80 "next_state" =
      BitVec.extractLsb' 0 80 (stepCodecBits (cin.bits "valid") (cin.bvs 80 "state_in")
        (cin.bvs 4 "cmd") (cin.bvs 8 "data_in") (cin.bvs 1 "bit_in")) := by
  rw [stepModule_leaf_out _ _ _ _ _ rfl rfl]
  simp [leafR, plumbCodecStepMod, codecStepExpr_eval, HEnv.setVal, HEnv.setBV, HEnv.setBit,
    HEnv.lookup, HExpr.eval]

theorem codec_child_resp (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbCodecStepMod cst cin).2.bvs 18 "resp" =
      BitVec.extractLsb' 80 18 (stepCodecBits (cin.bits "valid") (cin.bvs 80 "state_in")
        (cin.bvs 4 "cmd") (cin.bvs 8 "data_in") (cin.bvs 1 "bit_in")) := by
  rw [stepModule_leaf_out _ _ _ _ _ rfl rfl]
  simp [leafR, plumbCodecStepMod, codecStepExpr_eval, HEnv.setVal, HEnv.setBV, HEnv.setBit,
    HEnv.lookup, HExpr.eval]

theorem fifo_child_next (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbRxFifoMod cst cin).2.bvs 39 "next_state" =
      BitVec.extractLsb' 0 39 (stepRxFifoBits (cin.bvs 39 "state_in") (cin.bits "push")
        (cin.bvs 8 "push_data") (cin.bits "pop")) := by
  rw [stepModule_leaf_out _ _ _ _ _ rfl rfl]
  simp [leafR, plumbRxFifoMod, rxFifoStepExpr_eval, HEnv.setVal, HEnv.setBV, HEnv.setBit,
    HEnv.lookup, HExpr.eval]

theorem fifo_child_head (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbRxFifoMod cst cin).2.bvs 8 "head" =
      BitVec.extractLsb' 39 8 (stepRxFifoBits (cin.bvs 39 "state_in") (cin.bits "push")
        (cin.bvs 8 "push_data") (cin.bits "pop")) := by
  rw [stepModule_leaf_out _ _ _ _ _ rfl rfl]
  simp [leafR, plumbRxFifoMod, rxFifoStepExpr_eval, HEnv.setVal, HEnv.setBV, HEnv.setBit,
    HEnv.lookup, HExpr.eval]

theorem fifo_child_valid (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbRxFifoMod cst cin).2.bvs 1 "valid" =
      BitVec.extractLsb' 47 1 (stepRxFifoBits (cin.bvs 39 "state_in") (cin.bits "push")
        (cin.bvs 8 "push_data") (cin.bits "pop")) := by
  rw [stepModule_leaf_out _ _ _ _ _ rfl rfl]
  simp [leafR, plumbRxFifoMod, rxFifoStepExpr_eval, HEnv.setVal, HEnv.setBV, HEnv.setBit,
    HEnv.lookup, HExpr.eval]

theorem pinxbar_child (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbPinXbarMod cst cin).2.bvs 16 "out" =
      route16 (cin.bvs 16 "src") (cin.bvs 64 "sel64") := by
  rw [stepModule_leaf_out _ _ _ _ _ rfl rfl]
  simp [leafR, plumbPinXbarMod, route16Expr_eval, HEnv.setVal, HEnv.setBV, HEnv.setBit,
    HEnv.lookup, HExpr.eval]

theorem evtxbar_child (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbEventXbarMod cst cin).2.bvs 4 "out" =
      eventXbar (cin.bvs 4 "e0") (cin.bvs 4 "e1") (cin.bvs 4 "e2") (cin.bvs 4 "e3") := by
  rw [stepModule_leaf_out _ _ _ _ _ rfl rfl]
  simp [leafR, plumbEventXbarMod, eventXbarExpr_eval, HEnv.setVal, HEnv.setBV, HEnv.setBit,
    HEnv.lookup, HExpr.eval]

/-- Next contents of a memory without byte strobes: a plain write-or-keep. -/
theorem stepModule_mem_data (fuel : Nat) (lk : String → Option HModule) (m : HModule) (st : ModState)
    (inEnv : HEnv) (n : String) (mem : MemDecl)
    (hfind : m.mems.find? (fun (x : MemDecl) => x.name == n) = some mem)
    (hstrb : mem.wStrb = none) :
    ((stepModule fuel lk m st inEnv).1.mems n).data =
      let R := readEnvOf fuel lk m st inEnv
      if mem.wEn.eval R then
        (fun a => if a == (mem.wAddr.eval R).toNat % 2 ^ mem.addrWidth
                  then (mem.wData.eval R).toNat else (st.mems n).data a)
      else (st.mems n).data := by
  cases fuel <;>
  · rw [stepModule]
    simp only [ModState.mems, hfind, hstrb]
    rfl

/-! ## `PlumbCore`'s read environment, layer by layer -/

def inPass (m : ModState) (inEnv : HEnv) : HEnv :=
  plumbCoreMod.inputs.foldl (fun env p => env.setVal (t := p.ty) p.name (inEnv.lookup p.ty p.name)) m.regs

def wiresPass (E : HEnv) : HEnv :=
  plumbCoreMod.wires.foldl (fun env w => env.setVal (t := w.ty) w.name (w.expr.eval env)) E

def memPass (m : ModState) (E : HEnv) : HEnv :=
  plumbCoreMod.mems.foldl (fun env mem =>
    match mem.kind with
    | .combLUT =>
      let depth := 2 ^ mem.addrWidth
      let rAddr := (mem.rAddr.eval env).toNat % depth
      let rVal  := (m.mems mem.name).data rAddr
      let envA := env.setBV (w := mem.dataWidth) (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth rVal)
      mem.extraReads.foldl (fun e rp =>
        let ra := (rp.rAddr.eval env).toNat % depth
        let rv := (m.mems mem.name).data ra
        e.setBV (w := mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata" (BitVec.ofNat mem.dataWidth rv)) envA
    | .syncBRAM => env) E

def subPass (m : ModState) (E : HEnv) : HEnv :=
  (plumbCoreMod.submods.foldl (fun (acc : List (String × ModState) × HEnv) (sub : SubModInst) =>
        match plumbDesign.findModule sub.moduleName with
        | some cm =>
          let childIn := sub.inWires.foldl (fun (cenv : HEnv) (iw : SubInputWire) =>
            cenv.setVal (t := iw.ty) iw.portName (iw.expr.eval acc.2)) HEnv.empty
          let r := stepModule 8 plumbDesign.findModule cm (m.getChild sub.instName) childIn
          (acc.1 ++ [(sub.instName, r.1)], sub.outPorts.foldl (fun (e : HEnv) (op : PortDecl) =>
            e.setVal (t := op.ty) (sub.instName ++ "_" ++ op.name) (r.2.lookup op.ty op.name)) acc.2)
        | none => acc) ([], E)).2

/-- `PlumbCore`'s combinational settling rounds (`combPortCount plumbCoreMod` of them, see
    `LambdaHDL.stepModule`). They rewrite only wires, `combLUT` reads and submodule outputs, so
    registers and inputs read through them unchanged (`settle_bits`, `settle_bvs`). -/
def settle (m : ModState) (inEnv : HEnv) : HEnv :=
  Nat.repeat (fun e => subPass m (memPass m (wiresPass e))) (combPortCount plumbCoreMod) (inPass m inEnv)

theorem round_eq (m : ModState) (e : HEnv) :
    (roundOf 9 plumbDesign.findModule plumbCoreMod m e).2 = subPass m (memPass m (wiresPass e)) := rfl

theorem coreR_eq (m : ModState) (inEnv : HEnv) :
    readEnvOf 9 plumbDesign.findModule plumbCoreMod m inEnv =
      wiresPass (subPass m (memPass m (wiresPass (settle m inEnv)))) := by
  unfold readEnvOf settle
  simp only [round_eq]
  rfl

/-! ### Environment lookup lemmas (used as pre-rewrites so unselected values are never visited) -/

theorem setBit_bits_eq (e : HEnv) (n : String) (v : Bool) : (e.setBit n v).bits n = v := by
  simp [HEnv.setBit]

theorem setBit_bits_ne (e : HEnv) (n k : String) (v : Bool) (h : k ≠ n) :
    (e.setBit n v).bits k = e.bits k := by
  simp [HEnv.setBit, h]

theorem setBit_bvs (e : HEnv) (n k : String) (v : Bool) (w : Nat) :
    (e.setBit n v).bvs w k = e.bvs w k := rfl

theorem setBV_bits (e : HEnv) {w : Nat} (n k : String) (v : BitVec w) :
    (e.setBV n v).bits k = e.bits k := rfl

theorem setBV_bvs_eq (e : HEnv) {w : Nat} (n : String) (v : BitVec w) :
    (e.setBV n v).bvs w n = v := by
  simp [HEnv.setBV]

theorem setBV_bvs_ne (e : HEnv) {w w' : Nat} (n k : String) (v : BitVec w) (h : k ≠ n) :
    (e.setBV n v).bvs w' k = e.bvs w' k := by
  simp only [HEnv.setBV]; split
  · simp [h]
  · rfl

theorem setBV_bvs_diff (e : HEnv) {w w' : Nat} (n k : String) (v : BitVec w) (h : w' ≠ w) :
    (e.setBV n v).bvs w' k = e.bvs w' k := by
  simp [HEnv.setBV, h]

theorem find_lane : plumbDesign.findModule "PlumbLaneStep" = some plumbLaneStepMod := rfl
theorem find_codec : plumbDesign.findModule "PlumbCodecStep" = some plumbCodecStepMod := rfl
theorem find_fifo : plumbDesign.findModule "PlumbRxFifo" = some plumbRxFifoMod := rfl
theorem find_pin : plumbDesign.findModule "PlumbPinXbar" = some plumbPinXbarMod := rfl
theorem find_evt : plumbDesign.findModule "PlumbEventXbar" = some plumbEventXbarMod := rfl
theorem find_eth : plumbDesign.findModule "PlumbEthTxStep" = some plumbEthTxStepMod := rfl
theorem find_ver : plumbDesign.findModule "PlumbVerifier" = some plumbVerifierMod := rfl

theorem verifier_child_next (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbVerifierMod cst cin).2.bvs 21 "next_state" =
      ckStepBits (sel4 (cin.bvs 2 "wlane") (cin.bvs 21 "ck0") (cin.bvs 21 "ck1") (cin.bvs 21 "ck2")
        (cin.bvs 21 "ck3")) (cin.bvs 6 "waddr") (cin.bvs 16 "wword") := by
  rw [stepModule_leaf_out _ _ _ _ _ rfl rfl]
  simp only [leafR, plumbVerifierMod, List.foldl, HEnv.setVal, LambdaHDL.Proofs.eval_opt]
  simp (config := { decide := true }) only [↓setBV_bvs_eq, ↓setBV_bvs_ne, ↓setBit_bvs,
    ↓setBit_bits_eq, ↓setBit_bits_ne, ↓setBV_bits, ↓HEnv.lookup, HExpr.eval, eval_mux4_chain,
    HExpr.bvRef, HExpr.bitRef, ckStepExpr_eval, ckAllowExpr_eval, ckStatusExpr_eval, sel4, allowBits]

theorem verifier_child_allow (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbVerifierMod cst cin).2.bvs 4 "allow" =
      allowBits (cin.bvs 21 "ck0") (cin.bvs 21 "ck1") (cin.bvs 21 "ck2") (cin.bvs 21 "ck3")
        (cin.bvs 6 "pc0") (cin.bvs 6 "pc1") (cin.bvs 6 "pc2") (cin.bvs 6 "pc3") (cin.bits "bypass") := by
  rw [stepModule_leaf_out _ _ _ _ _ rfl rfl]
  simp only [leafR, plumbVerifierMod, List.foldl, HEnv.setVal, LambdaHDL.Proofs.eval_opt]
  simp (config := { decide := true }) only [↓setBV_bvs_eq, ↓setBV_bvs_ne, ↓setBit_bvs,
    ↓setBit_bits_eq, ↓setBit_bits_ne, ↓setBV_bits, ↓HEnv.lookup, HExpr.eval, eval_mux4_chain,
    HExpr.bvRef, HExpr.bitRef, ckStepExpr_eval, ckAllowExpr_eval, ckStatusExpr_eval, sel4, allowBits]

theorem verifier_child_status (f : Nat) (lk : String → Option HModule) (cst : ModState) (cin : HEnv) :
    (stepModule f lk plumbVerifierMod cst cin).2.bvs 8 "status" =
      ckStatusBits (sel4 (cin.bvs 2 "rblane") (cin.bvs 21 "ck0") (cin.bvs 21 "ck1") (cin.bvs 21 "ck2")
        (cin.bvs 21 "ck3")) (cin.bits "bypass") := by
  rw [stepModule_leaf_out _ _ _ _ _ rfl rfl]
  simp only [leafR, plumbVerifierMod, List.foldl, HEnv.setVal, LambdaHDL.Proofs.eval_opt]
  simp (config := { decide := true }) only [↓setBV_bvs_eq, ↓setBV_bvs_ne, ↓setBit_bvs,
    ↓setBit_bits_eq, ↓setBit_bits_ne, ↓setBV_bits, ↓HEnv.lookup, HExpr.eval, eval_mux4_chain,
    HExpr.bvRef, HExpr.bitRef, ckStepExpr_eval, ckAllowExpr_eval, ckStatusExpr_eval, sel4, allowBits]

/-- Resolve lookups through `setVal` chains; values that are not selected are never visited. -/
macro "lookup_simp" : tactic => `(tactic|
  simp (config := { decide := true }) only [↓setBit_bits_eq, ↓setBit_bits_ne, ↓setBit_bvs,
    ↓setBV_bits, ↓setBV_bvs_eq, ↓setBV_bvs_ne, ↓setBV_bvs_diff, String.reduceAppend, ↓HEnv.lookup,
    HExpr.eval, HExpr.bitRef, HExpr.bvRef, HExpr.priorityMux, List.foldr, eval_mux4_chain,
    Complement.complement, HAnd.hAnd, HOr.hOr, AndOp.and, OrOp.or, laneRegExpr, setSel64Expr,
    lane_child, codec_child_next, codec_child_resp, fifo_child_next, fifo_child_head,
    fifo_child_valid, pinxbar_child, evtxbar_child, Plumb.Proofs.EthTx.eth_child,
    Plumb.Proofs.EthTx.ethOverrideExpr_eval, Plumb.Proofs.EthTx.ethTxPairExpr_eval, verifier_child_next,
    verifier_child_allow, verifier_child_status])

macro "wires_simp" : tactic => `(tactic|
  (simp only [wiresPass, plumbCoreMod, List.foldl, HEnv.setVal]; lookup_simp))

/-! ### Wire layer (inner environment abstract) -/

section Wires
variable (E : HEnv)

theorem W_cfg_mode : (wiresPass E).bits "cfg_mode" =
    (BitVec.extractLsb' 7 1 (E.bvs 8 "ui_in") == 1#1) := by wires_simp
theorem W_cfg_sclk : (wiresPass E).bits "cfg_sclk" =
    (BitVec.extractLsb' 6 1 (E.bvs 8 "ui_in") == 1#1) := by wires_simp
theorem W_spi_active : (wiresPass E).bits "spi_active" =
    ((wiresPass E).bits "cfg_mode" || E.bits "stream_en") := by wires_simp
theorem W_cfg_rising : (wiresPass E).bits "cfg_rising" =
    ((wiresPass E).bits "spi_active" && (wiresPass E).bits "cfg_sclk" && !E.bits "cfg_prev_clk") := by
  wires_simp
theorem W_cfg_next_w : (wiresPass E).bvs 32 "cfg_next_w" =
    (E.bvs 31 "cfg_shift" ++ BitVec.extractLsb' 5 1 (E.bvs 8 "ui_in")) := by wires_simp
theorem W_word_done : (wiresPass E).bits "word_done" =
    ((wiresPass E).bits "cfg_rising" && (E.bvs 5 "cfg_bit_cnt" == 31#5)) := by wires_simp
theorem W_cfg_opcode : (wiresPass E).bvs 4 "cfg_opcode" =
    BitVec.extractLsb' 28 4 ((wiresPass E).bvs 32 "cfg_next_w") := by wires_simp
theorem W_cfg_commit : (wiresPass E).bits "cfg_commit" =
    ((wiresPass E).bits "cfg_mode" && (wiresPass E).bits "word_done") := by wires_simp
theorem W_push_commit : (wiresPass E).bits "push_commit" =
    ((wiresPass E).bits "word_done" && ((wiresPass E).bvs 4 "cfg_opcode" == 5#4)) := by wires_simp
theorem W_soft_rst : (wiresPass E).bits "soft_rst" =
    ((wiresPass E).bits "cfg_commit" && ((wiresPass E).bvs 4 "cfg_opcode" == 6#4)) := by wires_simp
theorem W_en0 : (wiresPass E).bits "en0" =
    (!(wiresPass E).bits "cfg_mode" && (BitVec.extractLsb' 0 1 (E.bvs 4 "lane_en") == 1#1)) := by
  wires_simp
theorem W_en1 : (wiresPass E).bits "en1" =
    (!(wiresPass E).bits "cfg_mode" && (BitVec.extractLsb' 1 1 (E.bvs 4 "lane_en") == 1#1)) := by
  wires_simp
theorem W_en2 : (wiresPass E).bits "en2" =
    (!(wiresPass E).bits "cfg_mode" && (BitVec.extractLsb' 2 1 (E.bvs 4 "lane_en") == 1#1)) := by
  wires_simp
theorem W_en3 : (wiresPass E).bits "en3" =
    (!(wiresPass E).bits "cfg_mode" && (BitVec.extractLsb' 3 1 (E.bvs 4 "lane_en") == 1#1)) := by
  wires_simp
theorem W_phys_in : (wiresPass E).bvs 16 "phys_in" = (E.bvs 8 "uio_in" ++ E.bvs 8 "ui_in") := by
  wires_simp
theorem W_all_out : (wiresPass E).bvs 16 "all_out" =
    ethOverride (E.bvs 83 "eth_st")
      ((BitVec.extractLsb' 38 4 (E.bvs 72 "lane3_st") ++ BitVec.extractLsb' 38 4 (E.bvs 72 "lane2_st")) ++
       (BitVec.extractLsb' 38 4 (E.bvs 72 "lane1_st") ++ BitVec.extractLsb' 38 4 (E.bvs 72 "lane0_st")))
      (ethTxPair (E.bvs 83 "eth_st")) := by
  wires_simp
theorem W_all_oe : (wiresPass E).bvs 16 "all_oe" =
    ethOverride (E.bvs 83 "eth_st")
      ((BitVec.extractLsb' 42 4 (E.bvs 72 "lane3_st") ++ BitVec.extractLsb' 42 4 (E.bvs 72 "lane2_st")) ++
       (BitVec.extractLsb' 42 4 (E.bvs 72 "lane1_st") ++ BitVec.extractLsb' 42 4 (E.bvs 72 "lane0_st")))
      3#2 := by
  wires_simp

/-- Names the wire layer binds. -/
def wireNames : List String :=
  ["cfg_mode", "cfg_sclk", "cfg_mosi", "spi_active", "cfg_rising", "cfg_next_w", "word_done",
   "cfg_opcode", "cfg_commit", "push_commit", "soft_rst", "en0", "en1", "en2", "en3", "phys_in",
   "all_out", "all_oe"]

theorem W_bits_pass (k : String) (hk : k ∉ wireNames) : (wiresPass E).bits k = E.bits k := by
  simp only [wireNames, List.mem_cons, List.not_mem_nil, not_or] at hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := hk
  simp only [wiresPass, plumbCoreMod, List.foldl, HEnv.setVal]
  simp only [setBit_bits_ne _ _ _ _ h1, setBit_bits_ne _ _ _ _ h2, setBit_bits_ne _ _ _ _ h4,
    setBit_bits_ne _ _ _ _ h5, setBit_bits_ne _ _ _ _ h7, setBit_bits_ne _ _ _ _ h9,
    setBit_bits_ne _ _ _ _ h10, setBit_bits_ne _ _ _ _ h11, setBit_bits_ne _ _ _ _ h12,
    setBit_bits_ne _ _ _ _ h13, setBit_bits_ne _ _ _ _ h14, setBit_bits_ne _ _ _ _ h15, setBV_bits]

theorem W_bvs_pass (w : Nat) (k : String) (hk : k ∉ wireNames) : (wiresPass E).bvs w k = E.bvs w k := by
  simp only [wireNames, List.mem_cons, List.not_mem_nil, not_or] at hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := hk
  simp only [wiresPass, plumbCoreMod, List.foldl, HEnv.setVal]
  simp only [setBit_bvs, setBV_bvs_ne _ _ _ _ h3, setBV_bvs_ne _ _ _ _ h6, setBV_bvs_ne _ _ _ _ h8,
    setBV_bvs_ne _ _ _ _ h16, setBV_bvs_ne _ _ _ _ h17, setBV_bvs_ne _ _ _ _ h18]

end Wires

/-! ### Memory-read and input layers -/

/-- The two Tiny Tapeout input buses as `PlumbCore` sees them. -/
def inEnvOf (ui uio : BitVec 8) : HEnv := (HEnv.empty.setBV "ui_in" ui).setBV "uio_in" uio

section MemIn
variable (m : ModState) (E : HEnv)

macro "mem_simp" : tactic => `(tactic|
  (simp only [memPass, plumbCoreMod, List.foldl, HEnv.setVal]; lookup_simp))

theorem M_imem0 : (memPass m E).bvs 16 "imem0_rdata" =
    BitVec.ofNat 16 ((m.mems "imem0").data ((BitVec.extractLsb' 0 6 (E.bvs 72 "lane0_st")).toNat % 2 ^ 6)) := by
  mem_simp
theorem M_imem1 : (memPass m E).bvs 16 "imem1_rdata" =
    BitVec.ofNat 16 ((m.mems "imem1").data ((BitVec.extractLsb' 0 6 (E.bvs 72 "lane1_st")).toNat % 2 ^ 6)) := by
  mem_simp
theorem M_imem2 : (memPass m E).bvs 16 "imem2_rdata" =
    BitVec.ofNat 16 ((m.mems "imem2").data ((BitVec.extractLsb' 0 6 (E.bvs 72 "lane2_st")).toNat % 2 ^ 6)) := by
  mem_simp
theorem M_imem3 : (memPass m E).bvs 16 "imem3_rdata" =
    BitVec.ofNat 16 ((m.mems "imem3").data ((BitVec.extractLsb' 0 6 (E.bvs 72 "lane3_st")).toNat % 2 ^ 6)) := by
  mem_simp

def memNames : List String := ["imem0_rdata", "imem1_rdata", "imem2_rdata", "imem3_rdata"]

theorem M_bits_pass (k : String) : (memPass m E).bits k = E.bits k := by
  simp only [memPass, plumbCoreMod, List.foldl, setBV_bits]

theorem M_bvs_pass (w : Nat) (k : String) (hk : k ∉ memNames) : (memPass m E).bvs w k = E.bvs w k := by
  simp only [memNames, List.mem_cons, List.not_mem_nil, not_or] at hk
  obtain ⟨h1, h2, h3, h4, -⟩ := hk
  simp only [memPass, plumbCoreMod, List.foldl, String.reduceAppend, setBV_bvs_ne _ _ _ _ h1, setBV_bvs_ne _ _ _ _ h2,
    setBV_bvs_ne _ _ _ _ h3, setBV_bvs_ne _ _ _ _ h4]

theorem I_ui (ui uio : BitVec 8) : (inPass m (inEnvOf ui uio)).bvs 8 "ui_in" = ui := by
  simp only [inPass, plumbCoreMod, inEnvOf, List.foldl, HEnv.setVal]; lookup_simp
theorem I_uio (ui uio : BitVec 8) : (inPass m (inEnvOf ui uio)).bvs 8 "uio_in" = uio := by
  simp only [inPass, plumbCoreMod, inEnvOf, List.foldl, HEnv.setVal]; lookup_simp
theorem I_bits_pass (inEnv : HEnv) (k : String) : (inPass m inEnv).bits k = m.regs.bits k := by
  simp only [inPass, plumbCoreMod, List.foldl, HEnv.setVal, setBV_bits]
theorem I_bvs_pass (inEnv : HEnv) (w : Nat) (k : String) (h1 : k ≠ "ui_in") (h2 : k ≠ "uio_in") :
    (inPass m inEnv).bvs w k = m.regs.bvs w k := by
  simp only [inPass, plumbCoreMod, List.foldl, HEnv.setVal, setBV_bvs_ne _ _ _ _ h1,
    setBV_bvs_ne _ _ _ _ h2]

end MemIn

/-! ### Submodule layer, one instance at a time (inner environment abstract) -/

/-- One submodule instance's contribution to the read environment: its outputs bound as
    `inst_port`, computed from the environment so far. -/
def subG (m : ModState) (acc : HEnv) (sub : SubModInst) : HEnv :=
  match plumbDesign.findModule sub.moduleName with
  | some cm =>
    let childIn := sub.inWires.foldl (fun (cenv : HEnv) (iw : SubInputWire) =>
      cenv.setVal (t := iw.ty) iw.portName (iw.expr.eval acc)) HEnv.empty
    let r := stepModule 8 plumbDesign.findModule cm (m.getChild sub.instName) childIn
    sub.outPorts.foldl (fun (e : HEnv) (op : PortDecl) =>
      e.setVal (t := op.ty) (sub.instName ++ "_" ++ op.name) (r.2.lookup op.ty op.name)) acc
  | none => acc

theorem foldl_snd {α β γ : Type} (f : α × β → γ → α × β) (g : β → γ → β)
    (h : ∀ a c, (f a c).2 = g a.2 c) (l : List γ) (init : α × β) :
    (l.foldl f init).2 = l.foldl g init.2 := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl]; rw [ih, h]

theorem subPass_eq (m : ModState) (E : HEnv) :
    subPass m E = plumbCoreMod.submods.foldl (subG m) E := by
  unfold subPass
  rw [foldl_snd _ (subG m)]
  intro a c
  unfold subG
  split <;> rfl

instance : Inhabited SubModInst := ⟨⟨"", "", [], []⟩⟩

/-- The `i`-th submodule instance of `PlumbCore`. -/
def subI (i : Nat) : SubModInst := plumbCoreMod.submods.getD i default

theorem submods_eq : plumbCoreMod.submods =
    [subI 0, subI 1, subI 2, subI 3, subI 4, subI 5, subI 6, subI 7, subI 8, subI 9, subI 10, subI 11,
     subI 12, subI 13, subI 14] := rfl

theorem setVal_bvs_pass {t : HType} (e : HEnv) (n k : String) (v : t.denote) (w : Nat) (h : k ≠ n) :
    (e.setVal n v).bvs w k = e.bvs w k := by
  cases t <;> simp only [HEnv.setVal]
  · rfl
  · exact setBV_bvs_ne _ _ _ _ h
  · rfl

theorem setVal_bits_bv {w' : Nat} (e : HEnv) (n k : String) (v : BitVec w') :
    (e.setVal (t := .bv w') n v).bits k = e.bits k := rfl

/-- Names `sub` binds. -/
def outNames (sub : SubModInst) : List String := sub.outPorts.map (fun p => sub.instName ++ "_" ++ p.name)

theorem foldl_setVal_bvs (ps : List PortDecl) (f : PortDecl → String) (val : (p : PortDecl) → p.ty.denote)
    (acc : HEnv) (w : Nat) (k : String) (hk : ∀ p ∈ ps, f p ≠ k) :
    (ps.foldl (fun e p => e.setVal (t := p.ty) (f p) (val p)) acc).bvs w k = acc.bvs w k := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl]
    rw [ih _ (fun x hx => hk x (List.mem_cons_of_mem _ hx))]
    exact setVal_bvs_pass _ _ _ _ _ (fun h => hk p List.mem_cons_self h.symm)

def isBV : HType → Bool
  | .bv _ => true
  | _ => false

theorem setVal_bits_pass (t : HType) (e : HEnv) (n k : String) (v : t.denote) (h : isBV t = true) :
    (e.setVal n v).bits k = e.bits k := by
  cases t
  · simp [isBV] at h
  · rfl
  · simp [isBV] at h

theorem foldl_setVal_bits (ps : List PortDecl) (f : PortDecl → String) (val : (p : PortDecl) → p.ty.denote)
    (acc : HEnv) (k : String) (hk : ps.all (fun p => isBV p.ty) = true) :
    (ps.foldl (fun e p => e.setVal (t := p.ty) (f p) (val p)) acc).bits k = acc.bits k := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hk
    simp only [List.foldl]
    rw [ih _ hk.2]
    exact setVal_bits_pass _ _ _ _ _ hk.1

theorem subG_bvs_pass (m : ModState) (acc : HEnv) (sub : SubModInst) (w : Nat) (k : String)
    (hk : k ∉ outNames sub) : (subG m acc sub).bvs w k = acc.bvs w k := by
  simp only [outNames, List.mem_map, not_exists, not_and] at hk
  unfold subG
  split
  · exact foldl_setVal_bvs _ (fun p => sub.instName ++ "_" ++ p.name) _ _ _ _ hk
  · rfl

theorem subG_bits_pass (m : ModState) (acc : HEnv) (sub : SubModInst) (k : String)
    (h : sub.outPorts.all (fun p => isBV p.ty) = true) : (subG m acc sub).bits k = acc.bits k := by
  unfold subG
  split
  · exact foldl_setVal_bits _ (fun p => sub.instName ++ "_" ++ p.name) _ _ _ h
  · rfl

/-- Lane asks for the shared codec this cycle. -/
def creq (en : Bool) (l : BitVec 72) (i : BitVec 16) : Bool :=
  en && BitVec.extractLsb' 46 8 l == 0#8 && BitVec.extractLsb' 12 4 i == Op.CODEC

/-- Lane pops its host FIFO this cycle (`HOST_RX`). -/
def hpop (en : Bool) (l : BitVec 72) (i : BitVec 16) : Bool :=
  en && BitVec.extractLsb' 46 8 l == 0#8 && BitVec.extractLsb' 12 4 i == Op.HOST_IO &&
    BitVec.extractLsb' 8 2 i == 1#2

/-- Register `rd` read out of a packed lane state (`laneRegExpr`). -/
def regSel (l : BitVec 72) (rd : BitVec 2) : BitVec 8 :=
  if rd == 0#2 then BitVec.extractLsb' 6 8 l
  else if rd == 1#2 then BitVec.extractLsb' 14 8 l
  else if rd == 2#2 then BitVec.extractLsb' 22 8 l
  else BitVec.extractLsb' 30 8 l

section CodecDefs
variable (E : HEnv)

def cq0 : Bool := creq (E.bits "en0") (E.bvs 72 "lane0_st") (E.bvs 16 "imem0_rdata")
def cq1 : Bool := creq (E.bits "en1") (E.bvs 72 "lane1_st") (E.bvs 16 "imem1_rdata")
def cq2 : Bool := creq (E.bits "en2") (E.bvs 72 "lane2_st") (E.bvs 16 "imem2_rdata")
def cq3 : Bool := creq (E.bits "en3") (E.bvs 72 "lane3_st") (E.bvs 16 "imem3_rdata")

/-- The 98-bit codec step `PlumbCore` computes from environment `E`. -/
def cres : BitVec 98 :=
  stepCodecBits (cq0 E || cq1 E || cq2 E || cq3 E) (E.bvs 80 "codec_st")
    (if cq0 E then BitVec.extractLsb' 0 4 (E.bvs 16 "imem0_rdata")
     else if cq1 E then BitVec.extractLsb' 0 4 (E.bvs 16 "imem1_rdata")
     else if cq2 E then BitVec.extractLsb' 0 4 (E.bvs 16 "imem2_rdata")
     else BitVec.extractLsb' 0 4 (E.bvs 16 "imem3_rdata"))
    (if cq0 E then regSel (E.bvs 72 "lane0_st") (BitVec.extractLsb' 10 2 (E.bvs 16 "imem0_rdata"))
     else if cq1 E then regSel (E.bvs 72 "lane1_st") (BitVec.extractLsb' 10 2 (E.bvs 16 "imem1_rdata"))
     else if cq2 E then regSel (E.bvs 72 "lane2_st") (BitVec.extractLsb' 10 2 (E.bvs 16 "imem2_rdata"))
     else regSel (E.bvs 72 "lane3_st") (BitVec.extractLsb' 10 2 (E.bvs 16 "imem3_rdata")))
    (if cq0 E then BitVec.extractLsb' 62 1 (E.bvs 72 "lane0_st")
     else if cq1 E then BitVec.extractLsb' 62 1 (E.bvs 72 "lane1_st")
     else if cq2 E then BitVec.extractLsb' 62 1 (E.bvs 72 "lane2_st")
     else BitVec.extractLsb' 62 1 (E.bvs 72 "lane3_st"))

/-- The 48-bit FIFO step of lane `k` (`fifo`, `en`, `lane`, `imem` are its signal names). -/
def fres (fifo en lane imem : String) (k : BitVec 2) : BitVec 48 :=
  stepRxFifoBits (E.bvs 39 fifo)
    (E.bits "push_commit" && BitVec.extractLsb' 24 2 (E.bvs 32 "cfg_next_w") == k)
    (BitVec.extractLsb' 0 8 (E.bvs 32 "cfg_next_w"))
    (hpop (E.bits en) (E.bvs 72 lane) (E.bvs 16 imem))

end CodecDefs

macro "inst_simp" : tactic => `(tactic|
  (simp only [subG, subI, plumbCoreMod, List.getD_cons_zero, List.getD_cons_succ, find_lane, find_codec,
     find_fifo, find_pin, find_evt, find_eth, find_ver, List.foldl, HEnv.setVal]
   lookup_simp
   try rfl))

section Inst
variable (m : ModState) (E : HEnv)

theorem G_in_xbar : (subG m E (subI 0)).bvs 16 "u_in_xbar_out" =
    route16 (E.bvs 16 "phys_in") (E.bvs 64 "in_sel64") := by inst_simp
theorem G_evt_xbar : (subG m E (subI 1)).bvs 4 "u_evt_xbar_out" =
    eventXbar (BitVec.extractLsb' 54 4 (E.bvs 72 "lane0_st")) (BitVec.extractLsb' 54 4 (E.bvs 72 "lane1_st"))
      (BitVec.extractLsb' 54 4 (E.bvs 72 "lane2_st")) (BitVec.extractLsb' 54 4 (E.bvs 72 "lane3_st")) := by
  inst_simp

macro "inst_simp2" : tactic => `(tactic|
  (simp only [subG, subI, plumbCoreMod, List.getD_cons_zero, List.getD_cons_succ, find_lane, find_codec,
     find_fifo, find_pin, find_evt, find_eth, find_ver, List.foldl, HEnv.setVal]
   lookup_simp
   try simp only [cres, cq0, cq1, cq2, cq3, creq, hpop, regSel, fres]
   try rfl))

theorem G_codec_next : (subG m E (subI 2)).bvs 80 "u_codec_step_next_state" =
    BitVec.extractLsb' 0 80 (cres E) := by inst_simp2
theorem G_codec_resp : (subG m E (subI 2)).bvs 18 "u_codec_step_resp" =
    BitVec.extractLsb' 80 18 (cres E) := by inst_simp2
theorem G_fifo0_next : (subG m E (subI 3)).bvs 39 "u_fifo0_next_state" =
    BitVec.extractLsb' 0 39 (fres E "fifo0_st" "en0" "lane0_st" "imem0_rdata" 0#2) := by inst_simp2
theorem G_fifo0_head : (subG m E (subI 3)).bvs 8 "u_fifo0_head" =
    BitVec.extractLsb' 39 8 (fres E "fifo0_st" "en0" "lane0_st" "imem0_rdata" 0#2) := by inst_simp2
theorem G_fifo0_valid : (subG m E (subI 3)).bvs 1 "u_fifo0_valid" =
    BitVec.extractLsb' 47 1 (fres E "fifo0_st" "en0" "lane0_st" "imem0_rdata" 0#2) := by inst_simp2
theorem G_fifo1_next : (subG m E (subI 4)).bvs 39 "u_fifo1_next_state" =
    BitVec.extractLsb' 0 39 (fres E "fifo1_st" "en1" "lane1_st" "imem1_rdata" 1#2) := by inst_simp2
theorem G_fifo1_head : (subG m E (subI 4)).bvs 8 "u_fifo1_head" =
    BitVec.extractLsb' 39 8 (fres E "fifo1_st" "en1" "lane1_st" "imem1_rdata" 1#2) := by inst_simp2
theorem G_fifo1_valid : (subG m E (subI 4)).bvs 1 "u_fifo1_valid" =
    BitVec.extractLsb' 47 1 (fres E "fifo1_st" "en1" "lane1_st" "imem1_rdata" 1#2) := by inst_simp2
theorem G_fifo2_next : (subG m E (subI 5)).bvs 39 "u_fifo2_next_state" =
    BitVec.extractLsb' 0 39 (fres E "fifo2_st" "en2" "lane2_st" "imem2_rdata" 2#2) := by inst_simp2
theorem G_fifo2_head : (subG m E (subI 5)).bvs 8 "u_fifo2_head" =
    BitVec.extractLsb' 39 8 (fres E "fifo2_st" "en2" "lane2_st" "imem2_rdata" 2#2) := by inst_simp2
theorem G_fifo2_valid : (subG m E (subI 5)).bvs 1 "u_fifo2_valid" =
    BitVec.extractLsb' 47 1 (fres E "fifo2_st" "en2" "lane2_st" "imem2_rdata" 2#2) := by inst_simp2
theorem G_fifo3_next : (subG m E (subI 6)).bvs 39 "u_fifo3_next_state" =
    BitVec.extractLsb' 0 39 (fres E "fifo3_st" "en3" "lane3_st" "imem3_rdata" 3#2) := by inst_simp2
theorem G_fifo3_head : (subG m E (subI 6)).bvs 8 "u_fifo3_head" =
    BitVec.extractLsb' 39 8 (fres E "fifo3_st" "en3" "lane3_st" "imem3_rdata" 3#2) := by inst_simp2
theorem G_fifo3_valid : (subG m E (subI 6)).bvs 1 "u_fifo3_valid" =
    BitVec.extractLsb' 47 1 (fres E "fifo3_st" "en3" "lane3_st" "imem3_rdata" 3#2) := by inst_simp2
theorem G_lane0 : (subG m E (subI 7)).bvs 72 "u_lane0_next_state" =
    stepLaneBits (E.bits "en0") (E.bvs 72 "lane0_st") (E.bvs 16 "imem0_rdata")
      (BitVec.extractLsb' 0 4 (E.bvs 16 "u_in_xbar_out")) (E.bvs 4 "u_evt_xbar_out")
      (E.bvs 8 "u_fifo0_head") (E.bvs 1 "u_fifo0_valid") (E.bvs 18 "u_codec_step_resp") := by inst_simp2
theorem G_lane1 : (subG m E (subI 8)).bvs 72 "u_lane1_next_state" =
    stepLaneBits (E.bits "en1") (E.bvs 72 "lane1_st") (E.bvs 16 "imem1_rdata")
      (BitVec.extractLsb' 4 4 (E.bvs 16 "u_in_xbar_out")) (E.bvs 4 "u_evt_xbar_out")
      (E.bvs 8 "u_fifo1_head") (E.bvs 1 "u_fifo1_valid") (E.bvs 18 "u_codec_step_resp") := by inst_simp2
theorem G_lane2 : (subG m E (subI 9)).bvs 72 "u_lane2_next_state" =
    stepLaneBits (E.bits "en2") (E.bvs 72 "lane2_st") (E.bvs 16 "imem2_rdata")
      (BitVec.extractLsb' 8 4 (E.bvs 16 "u_in_xbar_out")) (E.bvs 4 "u_evt_xbar_out")
      (E.bvs 8 "u_fifo2_head") (E.bvs 1 "u_fifo2_valid") (E.bvs 18 "u_codec_step_resp") := by inst_simp2
theorem G_lane3 : (subG m E (subI 10)).bvs 72 "u_lane3_next_state" =
    stepLaneBits (E.bits "en3") (E.bvs 72 "lane3_st") (E.bvs 16 "imem3_rdata")
      (BitVec.extractLsb' 12 4 (E.bvs 16 "u_in_xbar_out")) (E.bvs 4 "u_evt_xbar_out")
      (E.bvs 8 "u_fifo3_head") (E.bvs 1 "u_fifo3_valid") (E.bvs 18 "u_codec_step_resp") := by inst_simp2
theorem G_out : (subG m E (subI 11)).bvs 16 "u_out_xbar_out" =
    route16 (E.bvs 16 "all_out") (E.bvs 64 "out_sel64") := by inst_simp2
theorem G_oe : (subG m E (subI 12)).bvs 16 "u_oe_xbar_out" =
    route16 (E.bvs 16 "all_oe") (E.bvs 64 "out_sel64") := by inst_simp2
theorem G_ver_next : (subG m E (subI 14)).bvs 21 "u_verifier_next_state" =
    ckStepBits (sel4 (BitVec.extractLsb' 24 2 (E.bvs 32 "cfg_next_w")) (E.bvs 21 "ck0_st")
      (E.bvs 21 "ck1_st") (E.bvs 21 "ck2_st") (E.bvs 21 "ck3_st"))
      (BitVec.extractLsb' 16 6 (E.bvs 32 "cfg_next_w")) (BitVec.extractLsb' 0 16 (E.bvs 32 "cfg_next_w")) := by
  inst_simp2
theorem G_ver_allow : (subG m E (subI 14)).bvs 4 "u_verifier_allow" =
    allowBits (E.bvs 21 "ck0_st") (E.bvs 21 "ck1_st") (E.bvs 21 "ck2_st") (E.bvs 21 "ck3_st")
      (BitVec.extractLsb' 0 6 (E.bvs 72 "lane0_st")) (BitVec.extractLsb' 0 6 (E.bvs 72 "lane1_st"))
      (BitVec.extractLsb' 0 6 (E.bvs 72 "lane2_st")) (BitVec.extractLsb' 0 6 (E.bvs 72 "lane3_st"))
      (E.bits "bypass") := by
  inst_simp2
theorem G_ver_status : (subG m E (subI 14)).bvs 8 "u_verifier_status" =
    ckStatusBits (sel4 (E.bvs 2 "rb_lane") (E.bvs 21 "ck0_st") (E.bvs 21 "ck1_st") (E.bvs 21 "ck2_st")
      (E.bvs 21 "ck3_st")) (E.bits "bypass") := by
  inst_simp2

theorem P0_bvs (w : Nat) (k : String) (h : k ∉ ["u_in_xbar_out"]) : (subG m E (subI 0)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 0) = ["u_in_xbar_out"] from rfl]; exact h)
theorem P0_bits (k : String) : (subG m E (subI 0)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P1_bvs (w : Nat) (k : String) (h : k ∉ ["u_evt_xbar_out"]) : (subG m E (subI 1)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 1) = ["u_evt_xbar_out"] from rfl]; exact h)
theorem P1_bits (k : String) : (subG m E (subI 1)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P2_bvs (w : Nat) (k : String) (h : k ∉ ["u_codec_step_next_state", "u_codec_step_resp"]) : (subG m E (subI 2)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 2) = ["u_codec_step_next_state", "u_codec_step_resp"] from rfl]; exact h)
theorem P2_bits (k : String) : (subG m E (subI 2)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P3_bvs (w : Nat) (k : String) (h : k ∉ ["u_fifo0_next_state", "u_fifo0_head", "u_fifo0_valid"]) : (subG m E (subI 3)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 3) = ["u_fifo0_next_state", "u_fifo0_head", "u_fifo0_valid"] from rfl]; exact h)
theorem P3_bits (k : String) : (subG m E (subI 3)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P4_bvs (w : Nat) (k : String) (h : k ∉ ["u_fifo1_next_state", "u_fifo1_head", "u_fifo1_valid"]) : (subG m E (subI 4)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 4) = ["u_fifo1_next_state", "u_fifo1_head", "u_fifo1_valid"] from rfl]; exact h)
theorem P4_bits (k : String) : (subG m E (subI 4)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P5_bvs (w : Nat) (k : String) (h : k ∉ ["u_fifo2_next_state", "u_fifo2_head", "u_fifo2_valid"]) : (subG m E (subI 5)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 5) = ["u_fifo2_next_state", "u_fifo2_head", "u_fifo2_valid"] from rfl]; exact h)
theorem P5_bits (k : String) : (subG m E (subI 5)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P6_bvs (w : Nat) (k : String) (h : k ∉ ["u_fifo3_next_state", "u_fifo3_head", "u_fifo3_valid"]) : (subG m E (subI 6)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 6) = ["u_fifo3_next_state", "u_fifo3_head", "u_fifo3_valid"] from rfl]; exact h)
theorem P6_bits (k : String) : (subG m E (subI 6)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P7_bvs (w : Nat) (k : String) (h : k ∉ ["u_lane0_next_state"]) : (subG m E (subI 7)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 7) = ["u_lane0_next_state"] from rfl]; exact h)
theorem P7_bits (k : String) : (subG m E (subI 7)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P8_bvs (w : Nat) (k : String) (h : k ∉ ["u_lane1_next_state"]) : (subG m E (subI 8)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 8) = ["u_lane1_next_state"] from rfl]; exact h)
theorem P8_bits (k : String) : (subG m E (subI 8)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P9_bvs (w : Nat) (k : String) (h : k ∉ ["u_lane2_next_state"]) : (subG m E (subI 9)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 9) = ["u_lane2_next_state"] from rfl]; exact h)
theorem P9_bits (k : String) : (subG m E (subI 9)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P10_bvs (w : Nat) (k : String) (h : k ∉ ["u_lane3_next_state"]) : (subG m E (subI 10)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 10) = ["u_lane3_next_state"] from rfl]; exact h)
theorem P10_bits (k : String) : (subG m E (subI 10)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P11_bvs (w : Nat) (k : String) (h : k ∉ ["u_out_xbar_out"]) : (subG m E (subI 11)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 11) = ["u_out_xbar_out"] from rfl]; exact h)
theorem P11_bits (k : String) : (subG m E (subI 11)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P12_bvs (w : Nat) (k : String) (h : k ∉ ["u_oe_xbar_out"]) : (subG m E (subI 12)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 12) = ["u_oe_xbar_out"] from rfl]; exact h)
theorem P12_bits (k : String) : (subG m E (subI 12)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl
theorem P14_bvs (w : Nat) (k : String)
    (h : k ∉ ["u_verifier_next_state", "u_verifier_allow", "u_verifier_status"]) :
    (subG m E (subI 14)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by
    rw [show outNames (subI 14) = ["u_verifier_next_state", "u_verifier_allow", "u_verifier_status"]
      from rfl]; exact h)
theorem P14_bits (k : String) : (subG m E (subI 14)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl

theorem P13_bvs (w : Nat) (k : String) (h : k ∉ ["u_eth_next_state"]) : (subG m E (subI 13)).bvs w k = E.bvs w k :=
  subG_bvs_pass _ _ _ _ _ (by rw [show outNames (subI 13) = ["u_eth_next_state"] from rfl]; exact h)
theorem P13_bits (k : String) : (subG m E (subI 13)).bits k = E.bits k := subG_bits_pass _ _ _ _ rfl

theorem G_eth : (subG m E (subI 13)).bvs 83 "u_eth_next_state" =
    ethTxStep (E.bvs 83 "eth_st") (!E.bits "cfg_mode")
      (E.bits "cfg_commit" && E.bvs 4 "cfg_opcode" == 9#4)
      (BitVec.extractLsb' 0 18 (E.bvs 32 "cfg_next_w")) (E.bits "soft_rst") (E.bvs 4 "lane_en")
      ((BitVec.extractLsb' 71 1 (E.bvs 72 "lane3_st") ++ BitVec.extractLsb' 71 1 (E.bvs 72 "lane2_st")) ++
       (BitVec.extractLsb' 71 1 (E.bvs 72 "lane1_st") ++ BitVec.extractLsb' 71 1 (E.bvs 72 "lane0_st")))
      (BitVec.extractLsb' 63 8 (E.bvs 72 "lane0_st")) (BitVec.extractLsb' 63 8 (E.bvs 72 "lane1_st"))
      (BitVec.extractLsb' 63 8 (E.bvs 72 "lane2_st")) (BitVec.extractLsb' 63 8 (E.bvs 72 "lane3_st")) := by
  inst_simp

end Inst

/-- Names the submodule layer binds. -/
def subNames : List String :=
  ["u_in_xbar_out", "u_evt_xbar_out", "u_codec_step_next_state", "u_codec_step_resp",
   "u_fifo0_next_state", "u_fifo0_head", "u_fifo0_valid", "u_fifo1_next_state", "u_fifo1_head",
   "u_fifo1_valid", "u_fifo2_next_state", "u_fifo2_head", "u_fifo2_valid", "u_fifo3_next_state",
   "u_fifo3_head", "u_fifo3_valid", "u_lane0_next_state", "u_lane1_next_state",
   "u_lane2_next_state", "u_lane3_next_state", "u_out_xbar_out", "u_oe_xbar_out",
   "u_eth_next_state", "u_verifier_next_state", "u_verifier_allow", "u_verifier_status"]

theorem subPass_bits_pass (m : ModState) (E : HEnv) (k : String) : (subPass m E).bits k = E.bits k := by
  rw [subPass_eq, submods_eq]
  simp only [List.foldl, P0_bits, P1_bits, P2_bits, P3_bits, P4_bits, P5_bits, P6_bits, P7_bits,
    P8_bits, P9_bits, P10_bits, P11_bits, P12_bits, P13_bits, P14_bits]

theorem subPass_bvs_pass (m : ModState) (E : HEnv) (w : Nat) (k : String) (hk : k ∉ subNames) :
    (subPass m E).bvs w k = E.bvs w k := by
  simp only [subNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  rw [subPass_eq, submods_eq]
  simp (disch := simp [*]) only [List.foldl, P0_bvs, P1_bvs, P2_bvs, P3_bvs, P4_bvs, P5_bvs,
    P6_bvs, P7_bvs, P8_bvs, P9_bvs, P10_bvs, P11_bvs, P12_bvs, P13_bvs, P14_bvs]

theorem settle_bits (m : ModState) (inEnv : HEnv) (k : String) (h1 : k ∉ wireNames) :
    (settle m inEnv).bits k = (inPass m inEnv).bits k := by
  unfold settle
  generalize combPortCount plumbCoreMod = n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.repeat]
    rw [subPass_bits_pass, M_bits_pass, W_bits_pass _ _ h1, ih]

theorem settle_bvs (m : ModState) (inEnv : HEnv) (w : Nat) (k : String) (h1 : k ∉ wireNames)
    (h2 : k ∉ memNames) (h3 : k ∉ subNames) :
    (settle m inEnv).bvs w k = (inPass m inEnv).bvs w k := by
  unfold settle
  generalize combPortCount plumbCoreMod = n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.repeat]
    rw [subPass_bvs_pass _ _ _ _ h3, M_bvs_pass _ _ _ _ h2, W_bvs_pass _ _ _ h1, ih]

/-! ## Packing lemmas -/

theorem unpackLane_packLane (l : LaneState) : unpackLane (packLane l) = l := by
  cases l
  simp only [unpackLane, packLane, LaneState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> plumb_bv_bits_all

theorem unpackCodec_packCodec (c : CodecState) : unpackCodec (packCodec c) = c := by
  cases c
  simp only [unpackCodec, packCodec, CodecState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> plumb_bv_bits_all

theorem unpackRxFifo_packRxFifo (f : RxFifoState) : unpackRxFifo (packRxFifo f) = f := by
  cases f
  simp only [unpackRxFifo, packRxFifo, RxFifoState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> plumb_bv_bits_all

theorem unpackCodecResp_packCodecResp (r : CodecResp) : unpackCodecResp (packCodecResp r) = r := by
  cases r
  simp only [unpackCodecResp, packCodecResp, CodecResp.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> plumb_bv_bits_all

theorem lane_pc (l : LaneState) : BitVec.extractLsb' 0 6 (packLane l) = l.pc := by
  cases l; simp only [packLane]; plumb_bv_bits_all
theorem lane_r0 (l : LaneState) : BitVec.extractLsb' 6 8 (packLane l) = l.r0 := by
  cases l; simp only [packLane]; plumb_bv_bits_all
theorem lane_r1 (l : LaneState) : BitVec.extractLsb' 14 8 (packLane l) = l.r1 := by
  cases l; simp only [packLane]; plumb_bv_bits_all
theorem lane_r2 (l : LaneState) : BitVec.extractLsb' 22 8 (packLane l) = l.r2 := by
  cases l; simp only [packLane]; plumb_bv_bits_all
theorem lane_r3 (l : LaneState) : BitVec.extractLsb' 30 8 (packLane l) = l.r3 := by
  cases l; simp only [packLane]; plumb_bv_bits_all
theorem lane_outPin (l : LaneState) : BitVec.extractLsb' 38 4 (packLane l) = l.outPin := by
  cases l; simp only [packLane]; plumb_bv_bits_all
theorem lane_outOe (l : LaneState) : BitVec.extractLsb' 42 4 (packLane l) = l.outOe := by
  cases l; simp only [packLane]; plumb_bv_bits_all
theorem lane_delay (l : LaneState) : BitVec.extractLsb' 46 8 (packLane l) = l.delay := by
  cases l; simp only [packLane]; plumb_bv_bits_all
theorem lane_evtOut (l : LaneState) : BitVec.extractLsb' 54 4 (packLane l) = l.evtOut := by
  cases l; simp only [packLane]; plumb_bv_bits_all
theorem lane_carry (l : LaneState) : BitVec.extractLsb' 62 1 (packLane l) = l.carry := by
  cases l; simp only [packLane]; plumb_bv_bits_all
theorem lane_hostTx (l : LaneState) : BitVec.extractLsb' 63 8 (packLane l) = l.hostTx := by
  cases l; simp only [packLane]; plumb_bv_bits_all
theorem lane_hostTxVld (l : LaneState) : BitVec.extractLsb' 71 1 (packLane l) = l.hostTxVld := by
  cases l; simp only [packLane]; plumb_bv_bits_all

theorem regSel_packLane (l : LaneState) (rd : BitVec 2) : regSel (packLane l) rd = getReg l rd := by
  simp only [regSel, getReg, lane_r0, lane_r1, lane_r2, lane_r3]

theorem slice_resp (r : BitVec 18) (c : BitVec 80) : BitVec.extractLsb' 80 18 (r ++ c) = r := by
  plumb_bv_bits_all
theorem slice_next80 (r : BitVec 18) (c : BitVec 80) : BitVec.extractLsb' 0 80 (r ++ c) = c := by
  plumb_bv_bits_all
theorem slice_fifo_next (v : BitVec 1) (h : BitVec 8) (n : BitVec 39) :
    BitVec.extractLsb' 0 39 (v ++ h ++ n) = n := by plumb_bv_bits_all
theorem slice_fifo_head (v : BitVec 1) (h : BitVec 8) (n : BitVec 39) :
    BitVec.extractLsb' 39 8 (v ++ h ++ n) = h := by plumb_bv_bits_all
theorem slice_fifo_valid (v : BitVec 1) (h : BitVec 8) (n : BitVec 39) :
    BitVec.extractLsb' 47 1 (v ++ h ++ n) = v := by plumb_bv_bits_all

theorem stepCodecBits_pack (v : Bool) (c : CodecState) (cmd : BitVec 4) (d : BitVec 8) (b : BitVec 1) :
    stepCodecBits v (packCodec c) cmd d b =
      packCodecResp (stepCodec v c cmd d b).2 ++ packCodec (stepCodec v c cmd d b).1 := by
  simp only [stepCodecBits, unpackCodec_packCodec]

theorem stepRxFifoBits_pack (f : RxFifoState) (push : Bool) (d : BitVec 8) (pop : Bool) :
    stepRxFifoBits (packRxFifo f) push d pop =
      rxFifoValid f ++ rxFifoHead f ++ packRxFifo (stepRxFifo f push d pop) := by
  simp only [stepRxFifoBits, unpackRxFifo_packRxFifo]

theorem stepLaneBits_pack (en : Bool) (l : LaneState) (i : BitVec 16) (p e : BitVec 4) (h : BitVec 8)
    (hv : BitVec 1) (r : CodecResp) :
    stepLaneBits en (packLane l) i p e h hv (packCodecResp r) = packLane (stepLane en l i p e h hv r) := by
  simp only [stepLaneBits, unpackLane_packLane, unpackCodecResp_packCodecResp]

/-- An instruction-memory read of a well-related memory is the spec read. -/
theorem imem_read (data : Nat → Nat) (im : IMem) (pc : BitVec 6)
    (h : ∀ a, a < 64 → data a = (readIMem im (BitVec.ofNat 6 a)).toNat) :
    BitVec.ofNat 16 (data (pc.toNat % 2 ^ 6)) = readIMem im pc := by
  have hlt : pc.toNat < 64 := pc.isLt
  rw [Nat.mod_eq_of_lt (by simpa using hlt), h _ hlt]
  simp

theorem packLane_default : packLane {} = 0#72 := by decide
theorem packRxFifo_default : packRxFifo {} = 0#39 := by decide

/-! ## Rule layer: next register values from an abstract read environment `R` and state `S` -/

theorem ite_bits {c : Prop} [Decidable c] (e1 e2 : HEnv) (k : String) :
    (if c then e1 else e2).bits k = if c then e1.bits k else e2.bits k := by
  split <;> rfl
theorem ite_bvs {c : Prop} [Decidable c] {w : Nat} (e1 e2 : HEnv) (k : String) :
    (if c then e1 else e2).bvs w k = if c then e1.bvs w k else e2.bvs w k := by
  split <;> rfl

section Rules
variable (R S : HEnv)

abbrev nextRegs : HEnv := plumbCoreMod.rules.foldl (stepRule R) S

macro "rules_simp" : tactic => `(tactic|
  (simp only [nextRegs, plumbCoreMod, List.foldl, stepRule, RegUpdate.apply, HEnv.setVal]
   simp (config := { decide := true }) only [ite_bits, ite_bvs, ↓setBit_bits_eq, ↓setBit_bits_ne,
     ↓setBit_bvs, ↓setBV_bits, ↓setBV_bvs_eq, ↓setBV_bvs_ne, ↓setBV_bvs_diff, ↓HEnv.lookup,
     HExpr.eval, HExpr.bitRef, HExpr.bvRef, Complement.complement, HAnd.hAnd, HOr.hOr, AndOp.and,
     OrOp.or, HAdd.hAdd, Add.add, setSel64Expr, ite_self, ↓reduceIte]))

def commitOp (op : BitVec 4) : Bool := R.bits "cfg_commit" && (R.bvs 4 "cfg_opcode" == op)

theorem N_lane0 : (nextRegs R S).bvs 72 "lane0_st" =
    if !R.bits "cfg_mode" then R.bvs 72 "u_lane0_next_state"
    else if R.bits "soft_rst" then 0#72 else S.bvs 72 "lane0_st" := by rules_simp
theorem N_fifo0 : (nextRegs R S).bvs 39 "fifo0_st" = R.bvs 39 "u_fifo0_next_state" := by rules_simp
theorem N_lane1 : (nextRegs R S).bvs 72 "lane1_st" =
    if !R.bits "cfg_mode" then R.bvs 72 "u_lane1_next_state"
    else if R.bits "soft_rst" then 0#72 else S.bvs 72 "lane1_st" := by rules_simp
theorem N_fifo1 : (nextRegs R S).bvs 39 "fifo1_st" = R.bvs 39 "u_fifo1_next_state" := by rules_simp
theorem N_lane2 : (nextRegs R S).bvs 72 "lane2_st" =
    if !R.bits "cfg_mode" then R.bvs 72 "u_lane2_next_state"
    else if R.bits "soft_rst" then 0#72 else S.bvs 72 "lane2_st" := by rules_simp
theorem N_fifo2 : (nextRegs R S).bvs 39 "fifo2_st" = R.bvs 39 "u_fifo2_next_state" := by rules_simp
theorem N_lane3 : (nextRegs R S).bvs 72 "lane3_st" =
    if !R.bits "cfg_mode" then R.bvs 72 "u_lane3_next_state"
    else if R.bits "soft_rst" then 0#72 else S.bvs 72 "lane3_st" := by rules_simp
theorem N_fifo3 : (nextRegs R S).bvs 39 "fifo3_st" = R.bvs 39 "u_fifo3_next_state" := by rules_simp
theorem N_codec : (nextRegs R S).bvs 80 "codec_st" =
    if !R.bits "cfg_mode" then R.bvs 80 "u_codec_step_next_state"
    else if R.bits "soft_rst" then initCodecBits else S.bvs 80 "codec_st" := by rules_simp
theorem N_laneEn : (nextRegs R S).bvs 4 "lane_en" =
    if commitOp R 1#4 then
      R.bvs 4 "lane_en" &&& ~~~(sel4 (BitVec.extractLsb' 24 2 (R.bvs 32 "cfg_next_w")) 1#4 2#4 4#4 8#4)
    else if commitOp R 2#4 then
      BitVec.extractLsb' 0 4 (R.bvs 32 "cfg_next_w") &&& R.bvs 4 "u_verifier_allow"
    else S.bvs 4 "lane_en" := by
  rules_simp
  simp only [commitOp, sel4, eval_mux4_chain, HExpr.eval, HExpr.bvRef, HEnv.lookup]
  split <;> split <;> simp_all
theorem N_ck0 : (nextRegs R S).bvs 21 "ck0_st" =
    if commitOp R 1#4 then
      (if BitVec.extractLsb' 24 2 (R.bvs 32 "cfg_next_w") == 0#2 then R.bvs 21 "u_verifier_next_state"
       else R.bvs 21 "ck0_st")
    else S.bvs 21 "ck0_st" := by
  rules_simp; rfl
theorem N_ck1 : (nextRegs R S).bvs 21 "ck1_st" =
    if commitOp R 1#4 then
      (if BitVec.extractLsb' 24 2 (R.bvs 32 "cfg_next_w") == 1#2 then R.bvs 21 "u_verifier_next_state"
       else R.bvs 21 "ck1_st")
    else S.bvs 21 "ck1_st" := by
  rules_simp; rfl
theorem N_ck2 : (nextRegs R S).bvs 21 "ck2_st" =
    if commitOp R 1#4 then
      (if BitVec.extractLsb' 24 2 (R.bvs 32 "cfg_next_w") == 2#2 then R.bvs 21 "u_verifier_next_state"
       else R.bvs 21 "ck2_st")
    else S.bvs 21 "ck2_st" := by
  rules_simp; rfl
theorem N_ck3 : (nextRegs R S).bvs 21 "ck3_st" =
    if commitOp R 1#4 then
      (if BitVec.extractLsb' 24 2 (R.bvs 32 "cfg_next_w") == 3#2 then R.bvs 21 "u_verifier_next_state"
       else R.bvs 21 "ck3_st")
    else S.bvs 21 "ck3_st" := by
  rules_simp; rfl
theorem N_bypass : (nextRegs R S).bits "bypass" =
    if commitOp R 10#4 then (R.bits "bypass" || BitVec.extractLsb' 0 1 (R.bvs 32 "cfg_next_w") == 1#1)
    else S.bits "bypass" := by
  rules_simp; rfl
theorem N_rbStatus : (nextRegs R S).bits "rb_status" =
    if commitOp R 7#4 then (BitVec.extractLsb' 2 1 (R.bvs 32 "cfg_next_w") == 1#1)
    else S.bits "rb_status" := by
  rules_simp; rfl
theorem N_rbLane : (nextRegs R S).bvs 2 "rb_lane" =
    if commitOp R 7#4 then BitVec.extractLsb' 0 2 (R.bvs 32 "cfg_next_w") else S.bvs 2 "rb_lane" := by
  rules_simp; rfl
theorem N_streamEn : (nextRegs R S).bits "stream_en" =
    if commitOp R 8#4 then (BitVec.extractLsb' 0 1 (R.bvs 32 "cfg_next_w") == 1#1)
    else S.bits "stream_en" := by
  rules_simp; rfl
theorem N_outSel : (nextRegs R S).bvs 64 "out_sel64" =
    if commitOp R 3#4 then
      (R.bvs 64 "out_sel64" &&& ~~~(0xF#64 <<< (BitVec.extractLsb' 16 4 (R.bvs 32 "cfg_next_w") ++ 0#2).toNat)) |||
        (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 4 (R.bvs 32 "cfg_next_w")) <<<
          (BitVec.extractLsb' 16 4 (R.bvs 32 "cfg_next_w") ++ 0#2).toNat)
    else S.bvs 64 "out_sel64" := by
  rules_simp; rfl
theorem N_inSel : (nextRegs R S).bvs 64 "in_sel64" =
    if commitOp R 4#4 then
      (R.bvs 64 "in_sel64" &&& ~~~(0xF#64 <<< (BitVec.extractLsb' 16 4 (R.bvs 32 "cfg_next_w") ++ 0#2).toNat)) |||
        (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 4 (R.bvs 32 "cfg_next_w")) <<<
          (BitVec.extractLsb' 16 4 (R.bvs 32 "cfg_next_w") ++ 0#2).toNat)
    else S.bvs 64 "in_sel64" := by
  rules_simp; rfl
theorem N_cfgPrev : (nextRegs R S).bits "cfg_prev_clk" =
    if R.bits "spi_active" then R.bits "cfg_sclk" else false := by
  rules_simp
  cases R.bits "spi_active" <;> simp
theorem N_cfgShift : (nextRegs R S).bvs 31 "cfg_shift" =
    if R.bits "word_done" then 0#31
    else if R.bits "cfg_rising" && !(R.bvs 5 "cfg_bit_cnt" == 31#5) then
      BitVec.extractLsb' 0 31 (R.bvs 32 "cfg_next_w")
    else if !R.bits "spi_active" then 0#31 else S.bvs 31 "cfg_shift" := by
  rules_simp
theorem N_cfgCnt : (nextRegs R S).bvs 5 "cfg_bit_cnt" =
    if R.bits "word_done" then 0#5
    else if R.bits "cfg_rising" && !(R.bvs 5 "cfg_bit_cnt" == 31#5) then R.bvs 5 "cfg_bit_cnt" + 1#5
    else if !R.bits "spi_active" then 0#5 else S.bvs 5 "cfg_bit_cnt" := by
  rules_simp

theorem N_eth : (nextRegs R S).bvs 83 "eth_st" = R.bvs 83 "u_eth_next_state" := by rules_simp

end Rules

/-! ## The refinement relation and the spec-side signals of one cycle -/

/-- RTL state `m` holds spec state `s`: every `PlumbCore` register is the packed spec field, and
    each instruction memory agrees with the spec array on all 64 addresses. -/
structure Rel (s : ChipState) (m : ModState) : Prop where
  lane0  : m.regs.bvs 72 "lane0_st" = packLane s.lane0
  lane1  : m.regs.bvs 72 "lane1_st" = packLane s.lane1
  lane2  : m.regs.bvs 72 "lane2_st" = packLane s.lane2
  lane3  : m.regs.bvs 72 "lane3_st" = packLane s.lane3
  codec  : m.regs.bvs 80 "codec_st" = packCodec s.codec
  inSel  : m.regs.bvs 64 "in_sel64" = s.inSel64
  outSel : m.regs.bvs 64 "out_sel64" = s.outSel64
  laneEn : m.regs.bvs 4 "lane_en" = s.laneEn
  fifo0  : m.regs.bvs 39 "fifo0_st" = packRxFifo s.fifo0
  fifo1  : m.regs.bvs 39 "fifo1_st" = packRxFifo s.fifo1
  fifo2  : m.regs.bvs 39 "fifo2_st" = packRxFifo s.fifo2
  fifo3  : m.regs.bvs 39 "fifo3_st" = packRxFifo s.fifo3
  rbLane : m.regs.bvs 2 "rb_lane" = s.rbLane
  streamEn : m.regs.bits "stream_en" = s.streamEn
  cfgPrev  : m.regs.bits "cfg_prev_clk" = s.cfgPrevClk
  cfgShift : m.regs.bvs 31 "cfg_shift" = BitVec.extractLsb' 0 31 s.cfgShift
  cfgCnt   : m.regs.bvs 5 "cfg_bit_cnt" = s.cfgBitCnt
  imem0 : ∀ a, a < 64 → (m.mems "imem0").data a = (readIMem s.imem0 (BitVec.ofNat 6 a)).toNat
  imem1 : ∀ a, a < 64 → (m.mems "imem1").data a = (readIMem s.imem1 (BitVec.ofNat 6 a)).toNat
  imem2 : ∀ a, a < 64 → (m.mems "imem2").data a = (readIMem s.imem2 (BitVec.ofNat 6 a)).toNat
  imem3 : ∀ a, a < 64 → (m.mems "imem3").data a = (readIMem s.imem3 (BitVec.ofNat 6 a)).toNat
  size0 : s.imem0.size = 64
  size1 : s.imem1.size = 64
  size2 : s.imem2.size = 64
  size3 : s.imem3.size = 64
  ck0 : m.regs.bvs 21 "ck0_st" = packCk s.ck0
  ck1 : m.regs.bvs 21 "ck1_st" = packCk s.ck1
  ck2 : m.regs.bvs 21 "ck2_st" = packCk s.ck2
  ck3 : m.regs.bvs 21 "ck3_st" = packCk s.ck3
  bypass : m.regs.bits "bypass" = s.bypass
  rbStatus : m.regs.bits "rb_status" = s.rbStatus


/-! ## The spec-side signals of one cycle (mirroring the `let`s of `stepChip`) -/

namespace Sig
def cfgMode (ui : BitVec 8) : Bool := BitVec.extractLsb' 7 1 ui == 1#1
def cfgSclk (ui : BitVec 8) : Bool := BitVec.extractLsb' 6 1 ui == 1#1
def cfgMosi (ui : BitVec 8) : BitVec 1 := BitVec.extractLsb' 5 1 ui
def spiActive (s : ChipState) (ui : BitVec 8) : Bool := cfgMode ui || s.streamEn
def rising (s : ChipState) (ui : BitVec 8) : Bool := spiActive s ui && cfgSclk ui && !s.cfgPrevClk
def shifted (s : ChipState) (ui : BitVec 8) : BitVec 32 :=
  BitVec.extractLsb' 0 31 s.cfgShift ++ cfgMosi ui
def wordDone (s : ChipState) (ui : BitVec 8) : Bool := rising s ui && (s.cfgBitCnt == 31#5)
def op (s : ChipState) (ui : BitVec 8) : BitVec 4 := BitVec.extractLsb' 28 4 (shifted s ui)
def pushCommit (s : ChipState) (ui : BitVec 8) : Bool := wordDone s ui && (op s ui == 0x5#4)
def pushLane (s : ChipState) (ui : BitVec 8) : BitVec 2 := BitVec.extractLsb' 24 2 (shifted s ui)
def pushData (s : ChipState) (ui : BitVec 8) : BitVec 8 := BitVec.extractLsb' 0 8 (shifted s ui)
/-- Lane `k` runs: run mode and its enable bit set. -/
def en (s : ChipState) (ui : BitVec 8) (k : Nat) : Bool :=
  !cfgMode ui && (BitVec.extractLsb' k 1 s.laneEn == 1#1)
def pop (en : Bool) (l : LaneState) (i : BitVec 16) : Bool :=
  en && (l.delay == 0#8) && (BitVec.extractLsb' 12 4 i == Op.HOST_IO) && (BitVec.extractLsb' 8 2 i == 1#2)
/-- The shared codec step, arbitrated lane 0 > 1 > 2 > 3, exactly as `stepChip` does it. -/
noncomputable def codec (s : ChipState) (ui : BitVec 8) : CodecState × CodecResp :=
  let (v0, c0, d0, b0) := laneCodecReq (en s ui 0) s.lane0 (readIMem s.imem0 s.lane0.pc)
  let (v1, c1, d1, b1) := laneCodecReq (en s ui 1) s.lane1 (readIMem s.imem1 s.lane1.pc)
  let (v2, c2, d2, b2) := laneCodecReq (en s ui 2) s.lane2 (readIMem s.imem2 s.lane2.pc)
  let (v3, c3, d3, b3) := laneCodecReq (en s ui 3) s.lane3 (readIMem s.imem3 s.lane3.pc)
  stepCodec (v0 || v1 || v2 || v3) s.codec
    (if v0 then c0 else if v1 then c1 else if v2 then c2 else c3)
    (if v0 then d0 else if v1 then d1 else if v2 then d2 else d3)
    (if v0 then b0 else if v1 then b1 else if v2 then b2 else b3)
def evtBus (s : ChipState) : BitVec 4 :=
  eventXbar s.lane0.evtOut s.lane1.evtOut s.lane2.evtOut s.lane3.evtOut
def routedIn (s : ChipState) (ui uio : BitVec 8) : BitVec 16 := route16 (uio ++ ui) s.inSel64
end Sig

/-- The RTL read environment of one `PlumbCore` cycle. -/
abbrev RR (m : ModState) (ui uio : BitVec 8) : HEnv :=
  readEnvOf 9 plumbDesign.findModule plumbCoreMod m (inEnvOf ui uio)

/-- Push a lookup in the composed read environment down to registers and input pins. -/
macro "layers_simp" : tactic => `(tactic|
  (unfold RR; rw [coreR_eq, subPass_eq, submods_eq]
   simp only [List.foldl]
   simp (disch := decide) only [W_cfg_mode, W_cfg_sclk, W_spi_active, W_cfg_rising, W_cfg_next_w,
     W_word_done, W_cfg_opcode, W_cfg_commit, W_push_commit, W_soft_rst, W_en0, W_en1, W_en2, W_en3,
     W_phys_in, W_all_out, W_all_oe, W_bits_pass, W_bvs_pass,
     G_in_xbar, G_evt_xbar, G_codec_next, G_codec_resp, G_fifo0_next, G_fifo0_head, G_fifo0_valid, G_fifo1_next, G_fifo1_head, G_fifo1_valid, G_fifo2_next, G_fifo2_head, G_fifo2_valid, G_fifo3_next, G_fifo3_head, G_fifo3_valid, G_lane0, G_lane1, G_lane2, G_lane3, G_out, G_oe, G_ver_next, G_ver_allow, G_ver_status,
     P0_bvs, P0_bits, P1_bvs, P1_bits, P2_bvs, P2_bits, P3_bvs, P3_bits, P4_bvs, P4_bits, P5_bvs, P5_bits, P6_bvs, P6_bits, P7_bvs, P7_bits, P8_bvs, P8_bits, P9_bvs, P9_bits, P10_bvs, P10_bits, P11_bvs, P11_bits, P12_bvs, P12_bits, P13_bvs, P13_bits, P14_bvs, P14_bits, G_eth,
     M_imem0, M_imem1, M_imem2, M_imem3, M_bits_pass, M_bvs_pass,
     settle_bits, settle_bvs, I_ui, I_uio, I_bits_pass, I_bvs_pass, cres, cq0, cq1, cq2, cq3, fres]))

section Facts
variable {s : ChipState} {m : ModState} (hR : Rel s m) (ui uio : BitVec 8)
include hR

omit hR in
theorem R_cfg_mode : (RR m ui uio).bits "cfg_mode" = Sig.cfgMode ui := by
  layers_simp; rfl
omit hR in
theorem R_cfg_sclk : (RR m ui uio).bits "cfg_sclk" = Sig.cfgSclk ui := by
  layers_simp; rfl
theorem R_spi_active : (RR m ui uio).bits "spi_active" = Sig.spiActive s ui := by
  layers_simp; rw [hR.streamEn]; rfl
theorem R_cfg_rising : (RR m ui uio).bits "cfg_rising" = Sig.rising s ui := by
  layers_simp; rw [hR.streamEn, hR.cfgPrev]; rfl
theorem R_cfg_bit_cnt : (RR m ui uio).bvs 5 "cfg_bit_cnt" = s.cfgBitCnt := by
  layers_simp; rw [hR.cfgCnt]
theorem R_cfg_next_w : (RR m ui uio).bvs 32 "cfg_next_w" = Sig.shifted s ui := by
  layers_simp; rw [hR.cfgShift]; rfl
theorem R_word_done : (RR m ui uio).bits "word_done" = Sig.wordDone s ui := by
  layers_simp; rw [hR.streamEn, hR.cfgPrev, hR.cfgCnt]; rfl
theorem R_cfg_opcode : (RR m ui uio).bvs 4 "cfg_opcode" = Sig.op s ui := by
  layers_simp; rw [hR.cfgShift]; rfl
theorem R_cfg_commit : (RR m ui uio).bits "cfg_commit" = (Sig.cfgMode ui && Sig.wordDone s ui) := by
  layers_simp; rw [hR.streamEn, hR.cfgPrev, hR.cfgCnt]; rfl
theorem R_soft_rst : (RR m ui uio).bits "soft_rst" =
    (Sig.cfgMode ui && Sig.wordDone s ui && (Sig.op s ui == 6#4)) := by
  layers_simp; rw [hR.streamEn, hR.cfgPrev, hR.cfgCnt, hR.cfgShift]; rfl
theorem R_out_sel : (RR m ui uio).bvs 64 "out_sel64" = s.outSel64 := by
  layers_simp; rw [hR.outSel]
theorem R_in_sel : (RR m ui uio).bvs 64 "in_sel64" = s.inSel64 := by
  layers_simp; rw [hR.inSel]

end Facts

section Facts2
variable {s : ChipState} {m : ModState} (hR : Rel s m) (ui uio : BitVec 8)
include hR

macro "spec_simp" hR:term : tactic => `(tactic|
  (simp only [($hR).lane0, ($hR).lane1, ($hR).lane2, ($hR).lane3, ($hR).codec, ($hR).fifo0, ($hR).fifo1,
     ($hR).fifo2, ($hR).fifo3, ($hR).laneEn, ($hR).inSel, ($hR).outSel, ($hR).streamEn, ($hR).cfgPrev,
     ($hR).cfgShift, ($hR).cfgCnt, ($hR).rbLane, lane_pc, lane_delay, lane_carry, lane_evtOut, lane_outPin,
     lane_outOe, regSel_packLane, imem_read _ _ _ ($hR).imem0, imem_read _ _ _ ($hR).imem1,
     imem_read _ _ _ ($hR).imem2, imem_read _ _ _ ($hR).imem3, stepCodecBits_pack, slice_next80, slice_resp,
     stepRxFifoBits_pack, slice_fifo_next, slice_fifo_head, slice_fifo_valid, creq, hpop]))

set_option maxHeartbeats 1000000 in
theorem R_codec_next : (RR m ui uio).bvs 80 "u_codec_step_next_state" = packCodec (Sig.codec s ui).1 := by
  layers_simp
  spec_simp hR
  simp only [Sig.codec, laneCodecReq, Sig.en, Sig.cfgMode]
  try rfl

theorem R_fifo0_next : (RR m ui uio).bvs 39 "u_fifo0_next_state" =
    packRxFifo (stepRxFifo s.fifo0 (Sig.pushCommit s ui && (Sig.pushLane s ui == 0#2)) (Sig.pushData s ui)
      (Sig.pop (Sig.en s ui 0) s.lane0 (readIMem s.imem0 s.lane0.pc))) := by
  layers_simp
  spec_simp hR
  simp only [Sig.pop, Sig.en, Sig.cfgMode, Sig.pushCommit, Sig.pushLane, Sig.pushData, Sig.wordDone,
    Sig.rising, Sig.spiActive, Sig.op, Sig.shifted, Sig.cfgMosi, Sig.cfgSclk]
  try rfl

set_option maxHeartbeats 1000000 in
theorem R_lane0_next : (RR m ui uio).bvs 72 "u_lane0_next_state" =
    packLane (stepLane (Sig.en s ui 0) s.lane0 (readIMem s.imem0 s.lane0.pc)
      (BitVec.extractLsb' 0 4 (Sig.routedIn s ui uio)) (Sig.evtBus s) (rxFifoHead s.fifo0)
      (rxFifoValid s.fifo0) (Sig.codec s ui).2) := by
  layers_simp
  spec_simp hR
  simp only [Sig.en, Sig.cfgMode, Sig.routedIn, Sig.evtBus, stepLaneBits_pack]
  simp only [Sig.codec, laneCodecReq, Sig.en, Sig.cfgMode]
  try rfl

theorem R_fifo1_next : (RR m ui uio).bvs 39 "u_fifo1_next_state" =
    packRxFifo (stepRxFifo s.fifo1 (Sig.pushCommit s ui && (Sig.pushLane s ui == 1#2)) (Sig.pushData s ui)
      (Sig.pop (Sig.en s ui 1) s.lane1 (readIMem s.imem1 s.lane1.pc))) := by
  layers_simp
  spec_simp hR
  simp only [Sig.pop, Sig.en, Sig.cfgMode, Sig.pushCommit, Sig.pushLane, Sig.pushData, Sig.wordDone,
    Sig.rising, Sig.spiActive, Sig.op, Sig.shifted, Sig.cfgMosi, Sig.cfgSclk]
  try rfl

set_option maxHeartbeats 1000000 in
theorem R_lane1_next : (RR m ui uio).bvs 72 "u_lane1_next_state" =
    packLane (stepLane (Sig.en s ui 1) s.lane1 (readIMem s.imem1 s.lane1.pc)
      (BitVec.extractLsb' 4 4 (Sig.routedIn s ui uio)) (Sig.evtBus s) (rxFifoHead s.fifo1)
      (rxFifoValid s.fifo1) (Sig.codec s ui).2) := by
  layers_simp
  spec_simp hR
  simp only [Sig.en, Sig.cfgMode, Sig.routedIn, Sig.evtBus, stepLaneBits_pack]
  simp only [Sig.codec, laneCodecReq, Sig.en, Sig.cfgMode]
  try rfl

theorem R_fifo2_next : (RR m ui uio).bvs 39 "u_fifo2_next_state" =
    packRxFifo (stepRxFifo s.fifo2 (Sig.pushCommit s ui && (Sig.pushLane s ui == 2#2)) (Sig.pushData s ui)
      (Sig.pop (Sig.en s ui 2) s.lane2 (readIMem s.imem2 s.lane2.pc))) := by
  layers_simp
  spec_simp hR
  simp only [Sig.pop, Sig.en, Sig.cfgMode, Sig.pushCommit, Sig.pushLane, Sig.pushData, Sig.wordDone,
    Sig.rising, Sig.spiActive, Sig.op, Sig.shifted, Sig.cfgMosi, Sig.cfgSclk]
  try rfl

set_option maxHeartbeats 1000000 in
theorem R_lane2_next : (RR m ui uio).bvs 72 "u_lane2_next_state" =
    packLane (stepLane (Sig.en s ui 2) s.lane2 (readIMem s.imem2 s.lane2.pc)
      (BitVec.extractLsb' 8 4 (Sig.routedIn s ui uio)) (Sig.evtBus s) (rxFifoHead s.fifo2)
      (rxFifoValid s.fifo2) (Sig.codec s ui).2) := by
  layers_simp
  spec_simp hR
  simp only [Sig.en, Sig.cfgMode, Sig.routedIn, Sig.evtBus, stepLaneBits_pack]
  simp only [Sig.codec, laneCodecReq, Sig.en, Sig.cfgMode]
  try rfl

theorem R_fifo3_next : (RR m ui uio).bvs 39 "u_fifo3_next_state" =
    packRxFifo (stepRxFifo s.fifo3 (Sig.pushCommit s ui && (Sig.pushLane s ui == 3#2)) (Sig.pushData s ui)
      (Sig.pop (Sig.en s ui 3) s.lane3 (readIMem s.imem3 s.lane3.pc))) := by
  layers_simp
  spec_simp hR
  simp only [Sig.pop, Sig.en, Sig.cfgMode, Sig.pushCommit, Sig.pushLane, Sig.pushData, Sig.wordDone,
    Sig.rising, Sig.spiActive, Sig.op, Sig.shifted, Sig.cfgMosi, Sig.cfgSclk]
  try rfl

set_option maxHeartbeats 1000000 in
theorem R_lane3_next : (RR m ui uio).bvs 72 "u_lane3_next_state" =
    packLane (stepLane (Sig.en s ui 3) s.lane3 (readIMem s.imem3 s.lane3.pc)
      (BitVec.extractLsb' 12 4 (Sig.routedIn s ui uio)) (Sig.evtBus s) (rxFifoHead s.fifo3)
      (rxFifoValid s.fifo3) (Sig.codec s ui).2) := by
  layers_simp
  spec_simp hR
  simp only [Sig.en, Sig.cfgMode, Sig.routedIn, Sig.evtBus, stepLaneBits_pack]
  simp only [Sig.codec, laneCodecReq, Sig.en, Sig.cfgMode]
  try rfl

omit hR in
theorem app4 (a b c d : BitVec 4) : a ++ b ++ (c ++ d) = a ++ b ++ c ++ d := by plumb_bv_bits

theorem R_out {e : BitVec 83} (hE : m.regs.bvs 83 "eth_st" = e) : (RR m ui uio).bvs 16 "u_out_xbar_out" =
    route16 (ethOverride e (s.lane3.outPin ++ s.lane2.outPin ++ s.lane1.outPin ++ s.lane0.outPin)
      (ethTxPair e)) s.outSel64 := by
  layers_simp
  spec_simp hR
  rw [hE, app4]
theorem R_oe {e : BitVec 83} (hE : m.regs.bvs 83 "eth_st" = e) : (RR m ui uio).bvs 16 "u_oe_xbar_out" =
    route16 (ethOverride e (s.lane3.outOe ++ s.lane2.outOe ++ s.lane1.outOe ++ s.lane0.outOe) 3#2)
      s.outSel64 := by
  layers_simp
  spec_simp hR
  rw [hE, app4]
theorem R_eth_next {e : BitVec 83} (hE : m.regs.bvs 83 "eth_st" = e) :
    (RR m ui uio).bvs 83 "u_eth_next_state" = ethTxNext s e ui := by
  layers_simp
  spec_simp hR
  rw [hE]
  simp only [lane_hostTx, lane_hostTxVld]
  rfl
theorem R_rb_lane : (RR m ui uio).bvs 2 "rb_lane" = s.rbLane := by
  layers_simp; rw [hR.rbLane]
theorem R_lane0_st : (RR m ui uio).bvs 72 "lane0_st" = packLane s.lane0 := by layers_simp; rw [hR.lane0]
theorem R_lane1_st : (RR m ui uio).bvs 72 "lane1_st" = packLane s.lane1 := by layers_simp; rw [hR.lane1]
theorem R_lane2_st : (RR m ui uio).bvs 72 "lane2_st" = packLane s.lane2 := by layers_simp; rw [hR.lane2]
theorem R_lane3_st : (RR m ui uio).bvs 72 "lane3_st" = packLane s.lane3 := by layers_simp; rw [hR.lane3]
theorem R_codec_st : (RR m ui uio).bvs 80 "codec_st" = packCodec s.codec := by layers_simp; rw [hR.codec]
theorem R_lane_en : (RR m ui uio).bvs 4 "lane_en" = s.laneEn := by layers_simp; rw [hR.laneEn]
theorem R_push_commit : (RR m ui uio).bits "push_commit" = Sig.pushCommit s ui := by
  layers_simp; rw [hR.streamEn, hR.cfgPrev, hR.cfgCnt, hR.cfgShift]; rfl
theorem R_ck0_st : (RR m ui uio).bvs 21 "ck0_st" = packCk s.ck0 := by layers_simp; rw [hR.ck0]
theorem R_ck1_st : (RR m ui uio).bvs 21 "ck1_st" = packCk s.ck1 := by layers_simp; rw [hR.ck1]
theorem R_ck2_st : (RR m ui uio).bvs 21 "ck2_st" = packCk s.ck2 := by layers_simp; rw [hR.ck2]
theorem R_ck3_st : (RR m ui uio).bvs 21 "ck3_st" = packCk s.ck3 := by layers_simp; rw [hR.ck3]
theorem R_bypass : (RR m ui uio).bits "bypass" = s.bypass := by layers_simp; rw [hR.bypass]
theorem R_rb_status : (RR m ui uio).bits "rb_status" = s.rbStatus := by layers_simp; rw [hR.rbStatus]

omit hR in
theorem sel4_packCk (x : BitVec 2) (a b c d : CkState) :
    sel4 x (packCk a) (packCk b) (packCk c) (packCk d) = packCk (sel4 x a b c d) := by
  unfold sel4; split <;> try split <;> try split
  all_goals rfl

theorem R_ver_next : (RR m ui uio).bvs 21 "u_verifier_next_state" =
    packCk (ckStep (sel4 (BitVec.extractLsb' 24 2 (Sig.shifted s ui)) s.ck0 s.ck1 s.ck2 s.ck3)
      (BitVec.extractLsb' 16 6 (Sig.shifted s ui)) (BitVec.extractLsb' 0 16 (Sig.shifted s ui))) := by
  layers_simp
  rw [hR.cfgShift, hR.ck0, hR.ck1, hR.ck2, hR.ck3, sel4_packCk]
  simp only [ckStepBits, unpackCk_packCk]
  rfl
theorem R_ver_allow : (RR m ui uio).bvs 4 "u_verifier_allow" = allowMask s := by
  layers_simp
  rw [hR.ck0, hR.ck1, hR.ck2, hR.ck3, hR.lane0, hR.lane1, hR.lane2, hR.lane3, hR.bypass]
  simp only [allowBits, ckAllowBits, unpackCk_packCk, lane_pc, allowMask]
theorem R_ver_status : (RR m ui uio).bvs 8 "u_verifier_status" =
    ckStatus (sel4 s.rbLane s.ck0 s.ck1 s.ck2 s.ck3) s.bypass := by
  layers_simp
  rw [hR.ck0, hR.ck1, hR.ck2, hR.ck3, hR.rbLane, hR.bypass, sel4_packCk]
  simp only [ckStatusBits, unpackCk_packCk]

end Facts2

/-! ## The spec step, branch by branch -/

section SpecStep
variable (s : ChipState) (ui uio : BitVec 8)

def nextPrev : Bool := if Sig.spiActive s ui then Sig.cfgSclk ui else false
def nextShift : BitVec 32 :=
  if !Sig.spiActive s ui then 0#32
  else if Sig.rising s ui then (if s.cfgBitCnt == 31#5 then 0#32 else Sig.shifted s ui)
  else s.cfgShift
def nextCnt : BitVec 5 :=
  if !Sig.spiActive s ui then 0#5
  else if Sig.rising s ui then (if s.cfgBitCnt == 31#5 then 0#5 else s.cfgBitCnt + 1#5)
  else s.cfgBitCnt
def nextFifo (f : RxFifoState) (k : BitVec 2) (pop : Bool) : RxFifoState :=
  stepRxFifo f (Sig.pushCommit s ui && (Sig.pushLane s ui == k)) (Sig.pushData s ui) pop

theorem stepChip_cfg (h : Sig.cfgMode ui = true) :
    stepChip s true ui uio =
      { (if Sig.wordDone s ui then applyHostCmd s (Sig.shifted s ui) else s) with
        fifo0 := nextFifo s ui s.fifo0 0#2 false
        fifo1 := nextFifo s ui s.fifo1 1#2 false
        fifo2 := nextFifo s ui s.fifo2 2#2 false
        fifo3 := nextFifo s ui s.fifo3 3#2 false
        cfgPrevClk := nextPrev s ui
        cfgShift := nextShift s ui
        cfgBitCnt := nextCnt s ui } := by
  simp only [Sig.cfgMode] at h
  simp only [stepChip, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h, Sig.wordDone, Sig.rising, Sig.spiActive, Sig.cfgMode, Sig.cfgSclk, Sig.shifted, Sig.cfgMosi, Sig.pushCommit, Sig.pushLane, Sig.pushData, Sig.op, nextFifo, nextPrev, nextShift, nextCnt]

theorem route16Fast_eq (x : BitVec 16) (sel : BitVec 64) : route16Fast x sel = route16 x sel := by
  unfold route16Fast
  split
  · next heq =>
    have : sel = identitySel64 := by simpa using heq
    rw [this, route16_identity]
  · rfl

theorem stepChip_run (h : Sig.cfgMode ui = false) :
    stepChip s true ui uio =
      { s with
        lane0 := stepLane (Sig.en s ui 0) s.lane0 (readIMem s.imem0 s.lane0.pc)
          (BitVec.extractLsb' 0 4 (Sig.routedIn s ui uio))
          (Sig.evtBus s) (rxFifoHead s.fifo0) (rxFifoValid s.fifo0) (Sig.codec s ui).2
        lane1 := stepLane (Sig.en s ui 1) s.lane1 (readIMem s.imem1 s.lane1.pc)
          (BitVec.extractLsb' 4 4 (Sig.routedIn s ui uio))
          (Sig.evtBus s) (rxFifoHead s.fifo1) (rxFifoValid s.fifo1) (Sig.codec s ui).2
        lane2 := stepLane (Sig.en s ui 2) s.lane2 (readIMem s.imem2 s.lane2.pc)
          (BitVec.extractLsb' 8 4 (Sig.routedIn s ui uio))
          (Sig.evtBus s) (rxFifoHead s.fifo2) (rxFifoValid s.fifo2) (Sig.codec s ui).2
        lane3 := stepLane (Sig.en s ui 3) s.lane3 (readIMem s.imem3 s.lane3.pc)
          (BitVec.extractLsb' 12 4 (Sig.routedIn s ui uio))
          (Sig.evtBus s) (rxFifoHead s.fifo3) (rxFifoValid s.fifo3) (Sig.codec s ui).2
        codec := (Sig.codec s ui).1
        fifo0 := nextFifo s ui s.fifo0 0#2 (Sig.pop (Sig.en s ui 0) s.lane0 (readIMem s.imem0 s.lane0.pc))
        fifo1 := nextFifo s ui s.fifo1 1#2 (Sig.pop (Sig.en s ui 1) s.lane1 (readIMem s.imem1 s.lane1.pc))
        fifo2 := nextFifo s ui s.fifo2 2#2 (Sig.pop (Sig.en s ui 2) s.lane2 (readIMem s.imem2 s.lane2.pc))
        fifo3 := nextFifo s ui s.fifo3 3#2 (Sig.pop (Sig.en s ui 3) s.lane3 (readIMem s.imem3 s.lane3.pc))
        cfgPrevClk := nextPrev s ui
        cfgShift := nextShift s ui
        cfgBitCnt := nextCnt s ui } := by
  simp only [Sig.cfgMode] at h
  simp only [stepChip, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h, route16Fast_eq]
  simp only [Sig.en, Sig.codec, Sig.routedIn, Sig.evtBus, Sig.pop, h, Bool.not_false, Bool.true_and, Sig.wordDone, Sig.rising, Sig.spiActive, Sig.cfgMode, Sig.cfgSclk, Sig.shifted, Sig.cfgMosi, Sig.pushCommit, Sig.pushLane, Sig.pushData, Sig.op, nextFifo, nextPrev, nextShift, nextCnt]

end SpecStep

/-! ## Host commands, field by field -/

section AH
variable (s : ChipState) (w : BitVec 32)

macro "ah_simp" : tactic => `(tactic|
  (simp only [applyHostCmd]
   repeat' split
   all_goals simp_all))

theorem AH_lane0 : (applyHostCmd s w).lane0 = if BitVec.extractLsb' 28 4 w == 6#4 then {} else s.lane0 := by
  ah_simp
theorem AH_lane1 : (applyHostCmd s w).lane1 = if BitVec.extractLsb' 28 4 w == 6#4 then {} else s.lane1 := by
  ah_simp
theorem AH_lane2 : (applyHostCmd s w).lane2 = if BitVec.extractLsb' 28 4 w == 6#4 then {} else s.lane2 := by
  ah_simp
theorem AH_lane3 : (applyHostCmd s w).lane3 = if BitVec.extractLsb' 28 4 w == 6#4 then {} else s.lane3 := by
  ah_simp
theorem AH_codec : (applyHostCmd s w).codec = if BitVec.extractLsb' 28 4 w == 6#4 then {} else s.codec := by
  ah_simp
theorem AH_laneEn : (applyHostCmd s w).laneEn =
    if BitVec.extractLsb' 28 4 w == 1#4 then s.laneEn &&& ~~~(laneBit (BitVec.extractLsb' 24 2 w))
    else if BitVec.extractLsb' 28 4 w == 2#4 then BitVec.extractLsb' 0 4 w &&& allowMask s
    else s.laneEn := by
  ah_simp
theorem AH_ck0 : (applyHostCmd s w).ck0 =
    if BitVec.extractLsb' 28 4 w == 1#4 && BitVec.extractLsb' 24 2 w == 0#2 then
      ckStep s.ck0 (BitVec.extractLsb' 16 6 w) (BitVec.extractLsb' 0 16 w) else s.ck0 := by
  ah_simp
theorem AH_ck1 : (applyHostCmd s w).ck1 =
    if BitVec.extractLsb' 28 4 w == 1#4 && BitVec.extractLsb' 24 2 w == 1#2 then
      ckStep s.ck1 (BitVec.extractLsb' 16 6 w) (BitVec.extractLsb' 0 16 w) else s.ck1 := by
  ah_simp
theorem AH_ck2 : (applyHostCmd s w).ck2 =
    if BitVec.extractLsb' 28 4 w == 1#4 && BitVec.extractLsb' 24 2 w == 2#2 then
      ckStep s.ck2 (BitVec.extractLsb' 16 6 w) (BitVec.extractLsb' 0 16 w) else s.ck2 := by
  ah_simp
theorem AH_ck3 : (applyHostCmd s w).ck3 =
    if BitVec.extractLsb' 28 4 w == 1#4 && BitVec.extractLsb' 24 2 w == 3#2 then
      ckStep s.ck3 (BitVec.extractLsb' 16 6 w) (BitVec.extractLsb' 0 16 w) else s.ck3 := by
  ah_simp
theorem AH_bypass : (applyHostCmd s w).bypass =
    if BitVec.extractLsb' 28 4 w == 10#4 then (s.bypass || BitVec.extractLsb' 0 1 w == 1#1)
    else s.bypass := by
  ah_simp
theorem AH_rbStatus : (applyHostCmd s w).rbStatus =
    if BitVec.extractLsb' 28 4 w == 7#4 then (BitVec.extractLsb' 2 1 w == 1#1) else s.rbStatus := by
  ah_simp
theorem AH_outSel : (applyHostCmd s w).outSel64 =
    if BitVec.extractLsb' 28 4 w == 3#4 then
      setSel64 s.outSel64 (BitVec.extractLsb' 16 4 w) (BitVec.extractLsb' 0 4 w) else s.outSel64 := by
  ah_simp
theorem AH_inSel : (applyHostCmd s w).inSel64 =
    if BitVec.extractLsb' 28 4 w == 4#4 then
      setSel64 s.inSel64 (BitVec.extractLsb' 16 4 w) (BitVec.extractLsb' 0 4 w) else s.inSel64 := by
  ah_simp
theorem AH_rbLane : (applyHostCmd s w).rbLane =
    if BitVec.extractLsb' 28 4 w == 7#4 then BitVec.extractLsb' 0 2 w else s.rbLane := by
  ah_simp
theorem AH_streamEn : (applyHostCmd s w).streamEn =
    if BitVec.extractLsb' 28 4 w == 8#4 then (BitVec.extractLsb' 0 1 w == 1#1) else s.streamEn := by
  ah_simp
theorem AH_imem0 : (applyHostCmd s w).imem0 =
    if BitVec.extractLsb' 28 4 w == 1#4 && BitVec.extractLsb' 24 2 w == 0#2 then
      writeIMem s.imem0 (BitVec.extractLsb' 16 6 w) (BitVec.extractLsb' 0 16 w) else s.imem0 := by
  ah_simp
theorem AH_imem1 : (applyHostCmd s w).imem1 =
    if BitVec.extractLsb' 28 4 w == 1#4 && BitVec.extractLsb' 24 2 w == 1#2 then
      writeIMem s.imem1 (BitVec.extractLsb' 16 6 w) (BitVec.extractLsb' 0 16 w) else s.imem1 := by
  ah_simp
theorem AH_imem2 : (applyHostCmd s w).imem2 =
    if BitVec.extractLsb' 28 4 w == 1#4 && BitVec.extractLsb' 24 2 w == 2#2 then
      writeIMem s.imem2 (BitVec.extractLsb' 16 6 w) (BitVec.extractLsb' 0 16 w) else s.imem2 := by
  ah_simp
theorem AH_imem3 : (applyHostCmd s w).imem3 =
    if BitVec.extractLsb' 28 4 w == 1#4 && BitVec.extractLsb' 24 2 w == 3#2 then
      writeIMem s.imem3 (BitVec.extractLsb' 16 6 w) (BitVec.extractLsb' 0 16 w) else s.imem3 := by
  ah_simp

end AH

theorem setSel64_rtl (sel : BitVec 64) (idx v : BitVec 4) :
    setSel64 sel idx v =
      (sel &&& ~~~(0xF#64 <<< (idx ++ 0#2).toNat)) ||| (BitVec.zeroExtend 64 v <<< (idx ++ 0#2).toNat) := by
  have h : (idx ++ 0#2).toNat = idx.toNat * 4 := by
    rw [BitVec.toNat_append]
    simp [Nat.shiftLeft_eq]
  rw [h]
  rfl

theorem writeIMem_size (im : IMem) (a : BitVec 6) (v : BitVec 16) : (writeIMem im a v).size = im.size := by
  unfold writeIMem
  split
  · simp
  · rfl

theorem readIMem_writeIMem (im : IMem) (hs : im.size = 64) (a p : BitVec 6) (v : BitVec 16) :
    readIMem (writeIMem im a v) p = if p == a then v else readIMem im p := by
  have ha : a.toNat < im.size := by rw [hs]; exact a.isLt
  have hp : p.toNat < im.size := by rw [hs]; exact p.isLt
  unfold readIMem writeIMem
  rw [dif_pos ha]
  by_cases h : p = a
  · subst h
    simp [Array.getD, hp]
  · have hne : a.toNat ≠ p.toNat := fun e => h (BitVec.eq_of_toNat_eq e.symm)
    simp [Array.getD, hp, h, Array.getElem_set_ne _ _ hne]

/-! ## One cycle of the whole chip -/

theorem stepDesign_eq (m : ModState) (inEnv : HEnv) :
    stepDesign plumbDesign m inEnv = stepModule 9 plumbDesign.findModule plumbCoreMod m inEnv := rfl

theorem step_regs (m : ModState) (ui uio : BitVec 8) :
    (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs = nextRegs (RR m ui uio) m.regs := by
  rw [stepDesign_eq, stepModule_regs]

theorem imem_next (m : ModState) (ui uio : BitVec 8) (n : String) (k : BitVec 2)
    (mem : MemDecl) (hfind : plumbCoreMod.mems.find? (fun (x : MemDecl) => x.name == n) = some mem)
    (hstrb : mem.wStrb = none) (haw : mem.addrWidth = 6)
    (hwen : ∀ R : HEnv, mem.wEn.eval R =
      (R.bits "cfg_commit" && (R.bvs 4 "cfg_opcode" == 1#4) &&
        (BitVec.extractLsb' 24 2 (R.bvs 32 "cfg_next_w") == k)))
    (hwa : ∀ R : HEnv, (mem.wAddr.eval R).toNat = (BitVec.extractLsb' 16 6 (R.bvs 32 "cfg_next_w")).toNat)
    (hwd : ∀ R : HEnv, (mem.wData.eval R).toNat = (BitVec.extractLsb' 0 16 (R.bvs 32 "cfg_next_w")).toNat) :
    ((stepDesign plumbDesign m (inEnvOf ui uio)).1.mems n).data =
      if ((RR m ui uio).bits "cfg_commit" && ((RR m ui uio).bvs 4 "cfg_opcode" == 1#4) &&
          (BitVec.extractLsb' 24 2 ((RR m ui uio).bvs 32 "cfg_next_w") == k)) then
        (fun a => if a == (BitVec.extractLsb' 16 6 ((RR m ui uio).bvs 32 "cfg_next_w")).toNat % 2 ^ 6
          then (BitVec.extractLsb' 0 16 ((RR m ui uio).bvs 32 "cfg_next_w")).toNat else (m.mems n).data a)
      else (m.mems n).data := by
  rw [stepDesign_eq, stepModule_mem_data _ _ _ _ _ n mem hfind hstrb]
  simp only [hwen, hwa, hwd, haw]

theorem imem_next_ex (m : ModState) (ui uio : BitVec 8) (n : String) (k : BitVec 2)
    (h : ∃ mem : MemDecl, plumbCoreMod.mems.find? (fun (x : MemDecl) => x.name == n) = some mem ∧
      mem.wStrb = none ∧ mem.addrWidth = 6 ∧
      (∀ R : HEnv, mem.wEn.eval R =
        (R.bits "cfg_commit" && (R.bvs 4 "cfg_opcode" == 1#4) &&
          (BitVec.extractLsb' 24 2 (R.bvs 32 "cfg_next_w") == k))) ∧
      (∀ R : HEnv, (mem.wAddr.eval R).toNat = (BitVec.extractLsb' 16 6 (R.bvs 32 "cfg_next_w")).toNat) ∧
      (∀ R : HEnv, (mem.wData.eval R).toNat = (BitVec.extractLsb' 0 16 (R.bvs 32 "cfg_next_w")).toNat)) :
    ((stepDesign plumbDesign m (inEnvOf ui uio)).1.mems n).data =
      if ((RR m ui uio).bits "cfg_commit" && ((RR m ui uio).bvs 4 "cfg_opcode" == 1#4) &&
          (BitVec.extractLsb' 24 2 ((RR m ui uio).bvs 32 "cfg_next_w") == k)) then
        (fun a => if a == (BitVec.extractLsb' 16 6 ((RR m ui uio).bvs 32 "cfg_next_w")).toNat % 2 ^ 6
          then (BitVec.extractLsb' 0 16 ((RR m ui uio).bvs 32 "cfg_next_w")).toNat else (m.mems n).data a)
      else (m.mems n).data := by
  obtain ⟨mem, h1, h2, h3, h4, h5, h6⟩ := h
  exact imem_next m ui uio n k mem h1 h2 h3 h4 h5 h6

theorem imem_decl0 : ∃ mem : MemDecl, plumbCoreMod.mems.find? (fun (x : MemDecl) => x.name == "imem0") = some mem ∧
      mem.wStrb = none ∧ mem.addrWidth = 6 ∧
      (∀ R : HEnv, mem.wEn.eval R =
        (R.bits "cfg_commit" && (R.bvs 4 "cfg_opcode" == 1#4) &&
          (BitVec.extractLsb' 24 2 (R.bvs 32 "cfg_next_w") == 0#2))) ∧
      (∀ R : HEnv, (mem.wAddr.eval R).toNat = (BitVec.extractLsb' 16 6 (R.bvs 32 "cfg_next_w")).toNat) ∧
      (∀ R : HEnv, (mem.wData.eval R).toNat = (BitVec.extractLsb' 0 16 (R.bvs 32 "cfg_next_w")).toNat) := by
  refine ⟨_, rfl, rfl, rfl, fun R => ?_, fun R => ?_, fun R => ?_⟩ <;> rfl

theorem imem_decl1 : ∃ mem : MemDecl, plumbCoreMod.mems.find? (fun (x : MemDecl) => x.name == "imem1") = some mem ∧
      mem.wStrb = none ∧ mem.addrWidth = 6 ∧
      (∀ R : HEnv, mem.wEn.eval R =
        (R.bits "cfg_commit" && (R.bvs 4 "cfg_opcode" == 1#4) &&
          (BitVec.extractLsb' 24 2 (R.bvs 32 "cfg_next_w") == 1#2))) ∧
      (∀ R : HEnv, (mem.wAddr.eval R).toNat = (BitVec.extractLsb' 16 6 (R.bvs 32 "cfg_next_w")).toNat) ∧
      (∀ R : HEnv, (mem.wData.eval R).toNat = (BitVec.extractLsb' 0 16 (R.bvs 32 "cfg_next_w")).toNat) := by
  refine ⟨_, rfl, rfl, rfl, fun R => ?_, fun R => ?_, fun R => ?_⟩ <;> rfl

theorem imem_decl2 : ∃ mem : MemDecl, plumbCoreMod.mems.find? (fun (x : MemDecl) => x.name == "imem2") = some mem ∧
      mem.wStrb = none ∧ mem.addrWidth = 6 ∧
      (∀ R : HEnv, mem.wEn.eval R =
        (R.bits "cfg_commit" && (R.bvs 4 "cfg_opcode" == 1#4) &&
          (BitVec.extractLsb' 24 2 (R.bvs 32 "cfg_next_w") == 2#2))) ∧
      (∀ R : HEnv, (mem.wAddr.eval R).toNat = (BitVec.extractLsb' 16 6 (R.bvs 32 "cfg_next_w")).toNat) ∧
      (∀ R : HEnv, (mem.wData.eval R).toNat = (BitVec.extractLsb' 0 16 (R.bvs 32 "cfg_next_w")).toNat) := by
  refine ⟨_, rfl, rfl, rfl, fun R => ?_, fun R => ?_, fun R => ?_⟩ <;> rfl

theorem imem_decl3 : ∃ mem : MemDecl, plumbCoreMod.mems.find? (fun (x : MemDecl) => x.name == "imem3") = some mem ∧
      mem.wStrb = none ∧ mem.addrWidth = 6 ∧
      (∀ R : HEnv, mem.wEn.eval R =
        (R.bits "cfg_commit" && (R.bvs 4 "cfg_opcode" == 1#4) &&
          (BitVec.extractLsb' 24 2 (R.bvs 32 "cfg_next_w") == 3#2))) ∧
      (∀ R : HEnv, (mem.wAddr.eval R).toNat = (BitVec.extractLsb' 16 6 (R.bvs 32 "cfg_next_w")).toNat) ∧
      (∀ R : HEnv, (mem.wData.eval R).toNat = (BitVec.extractLsb' 0 16 (R.bvs 32 "cfg_next_w")).toNat) := by
  refine ⟨_, rfl, rfl, rfl, fun R => ?_, fun R => ?_, fun R => ?_⟩ <;> rfl

/-! ### Spec fields that do not depend on the branch -/

section SpecFields
variable (s : ChipState) (ui uio : BitVec 8)

macro "both_branches" : tactic => `(tactic|
  (cases hc : Sig.cfgMode ui
   · rw [stepChip_run s ui uio hc]
     try simp [Sig.pop, Sig.en, hc]
   · rw [stepChip_cfg s ui uio hc]
     try simp [Sig.pop, Sig.en, hc]))

theorem sc_prev : (stepChip s true ui uio).cfgPrevClk = nextPrev s ui := by both_branches
theorem sc_shift : (stepChip s true ui uio).cfgShift = nextShift s ui := by both_branches
theorem sc_cnt : (stepChip s true ui uio).cfgBitCnt = nextCnt s ui := by both_branches
theorem sc_fifo0 : (stepChip s true ui uio).fifo0 =
    nextFifo s ui s.fifo0 0#2 (Sig.pop (Sig.en s ui 0) s.lane0 (readIMem s.imem0 s.lane0.pc)) := by both_branches
theorem sc_fifo1 : (stepChip s true ui uio).fifo1 =
    nextFifo s ui s.fifo1 1#2 (Sig.pop (Sig.en s ui 1) s.lane1 (readIMem s.imem1 s.lane1.pc)) := by both_branches
theorem sc_fifo2 : (stepChip s true ui uio).fifo2 =
    nextFifo s ui s.fifo2 2#2 (Sig.pop (Sig.en s ui 2) s.lane2 (readIMem s.imem2 s.lane2.pc)) := by both_branches
theorem sc_fifo3 : (stepChip s true ui uio).fifo3 =
    nextFifo s ui s.fifo3 3#2 (Sig.pop (Sig.en s ui 3) s.lane3 (readIMem s.imem3 s.lane3.pc)) := by both_branches

/-- The condition under which the host writes instruction memory `k` this cycle. -/
def imemWrite (k : BitVec 2) : Bool :=
  Sig.cfgMode ui && Sig.wordDone s ui && (Sig.op s ui == 1#4) &&
    (BitVec.extractLsb' 24 2 (Sig.shifted s ui) == k)

macro "imem_branches" : tactic => `(tactic|
  (simp only [imemWrite]
   by_cases hc : Sig.cfgMode ui = true
   · rw [stepChip_cfg s ui uio hc]
     by_cases hw : Sig.wordDone s ui = true <;> simp [hc, hw, AH_imem0, AH_imem1, AH_imem2, AH_imem3, Sig.op]
   · have hc' : Sig.cfgMode ui = false := by simpa using hc
     rw [stepChip_run s ui uio hc']; simp [hc']))

theorem sc_imem0 : (stepChip s true ui uio).imem0 =
    if imemWrite s ui 0#2 then writeIMem s.imem0 (BitVec.extractLsb' 16 6 (Sig.shifted s ui))
      (BitVec.extractLsb' 0 16 (Sig.shifted s ui)) else s.imem0 := by imem_branches
theorem sc_imem1 : (stepChip s true ui uio).imem1 =
    if imemWrite s ui 1#2 then writeIMem s.imem1 (BitVec.extractLsb' 16 6 (Sig.shifted s ui))
      (BitVec.extractLsb' 0 16 (Sig.shifted s ui)) else s.imem1 := by imem_branches
theorem sc_imem2 : (stepChip s true ui uio).imem2 =
    if imemWrite s ui 2#2 then writeIMem s.imem2 (BitVec.extractLsb' 16 6 (Sig.shifted s ui))
      (BitVec.extractLsb' 0 16 (Sig.shifted s ui)) else s.imem2 := by imem_branches
theorem sc_imem3 : (stepChip s true ui uio).imem3 =
    if imemWrite s ui 3#2 then writeIMem s.imem3 (BitVec.extractLsb' 16 6 (Sig.shifted s ui))
      (BitVec.extractLsb' 0 16 (Sig.shifted s ui)) else s.imem3 := by imem_branches

macro "ck_branches" : tactic => `(tactic|
  (simp only [imemWrite]
   by_cases hc : Sig.cfgMode ui = true
   · rw [stepChip_cfg s ui uio hc]
     by_cases hw : Sig.wordDone s ui = true <;> simp [hc, hw, AH_ck0, AH_ck1, AH_ck2, AH_ck3, Sig.op]
   · have hc' : Sig.cfgMode ui = false := by simpa using hc
     rw [stepChip_run s ui uio hc']; simp [hc']))

theorem sc_ck0 : (stepChip s true ui uio).ck0 =
    if imemWrite s ui 0#2 then ckStep s.ck0 (BitVec.extractLsb' 16 6 (Sig.shifted s ui))
      (BitVec.extractLsb' 0 16 (Sig.shifted s ui)) else s.ck0 := by ck_branches
theorem sc_ck1 : (stepChip s true ui uio).ck1 =
    if imemWrite s ui 1#2 then ckStep s.ck1 (BitVec.extractLsb' 16 6 (Sig.shifted s ui))
      (BitVec.extractLsb' 0 16 (Sig.shifted s ui)) else s.ck1 := by ck_branches
theorem sc_ck2 : (stepChip s true ui uio).ck2 =
    if imemWrite s ui 2#2 then ckStep s.ck2 (BitVec.extractLsb' 16 6 (Sig.shifted s ui))
      (BitVec.extractLsb' 0 16 (Sig.shifted s ui)) else s.ck2 := by ck_branches
theorem sc_ck3 : (stepChip s true ui uio).ck3 =
    if imemWrite s ui 3#2 then ckStep s.ck3 (BitVec.extractLsb' 16 6 (Sig.shifted s ui))
      (BitVec.extractLsb' 0 16 (Sig.shifted s ui)) else s.ck3 := by ck_branches

end SpecFields

/-! ### Each related register after one cycle -/

theorem commitOp_eq (R : HEnv) (op : BitVec 4) :
    commitOp R op = (R.bits "cfg_commit" && (R.bvs 4 "cfg_opcode" == op)) := rfl

section StepFields
variable {s : ChipState} {m : ModState} (hR : Rel s m) (ui uio : BitVec 8)
include hR

macro "lane_field" ah:ident : tactic => `(tactic|
  (cases hc : Sig.cfgMode ui
   · rw [stepChip_run s ui uio hc]; simp
   · rw [stepChip_cfg s ui uio hc]
     cases hw : Sig.wordDone s ui <;>
       cases ho : (BitVec.extractLsb' 28 4 (Sig.shifted s ui) == 6#4) <;>
       simp [hw, ho, $ah:ident, Sig.op, packLane_default, initCodecBits]))

theorem F_lane0 : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 72 "lane0_st" =
    packLane (stepChip s true ui uio).lane0 := by
  rw [step_regs, N_lane0, R_cfg_mode, R_soft_rst hR, R_lane0_next hR, hR.lane0]
  lane_field AH_lane0
theorem F_lane1 : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 72 "lane1_st" =
    packLane (stepChip s true ui uio).lane1 := by
  rw [step_regs, N_lane1, R_cfg_mode, R_soft_rst hR, R_lane1_next hR, hR.lane1]
  lane_field AH_lane1
theorem F_lane2 : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 72 "lane2_st" =
    packLane (stepChip s true ui uio).lane2 := by
  rw [step_regs, N_lane2, R_cfg_mode, R_soft_rst hR, R_lane2_next hR, hR.lane2]
  lane_field AH_lane2
theorem F_lane3 : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 72 "lane3_st" =
    packLane (stepChip s true ui uio).lane3 := by
  rw [step_regs, N_lane3, R_cfg_mode, R_soft_rst hR, R_lane3_next hR, hR.lane3]
  lane_field AH_lane3
theorem F_codec : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 80 "codec_st" =
    packCodec (stepChip s true ui uio).codec := by
  rw [step_regs, N_codec, R_cfg_mode, R_soft_rst hR, R_codec_next hR, hR.codec]
  lane_field AH_codec

theorem F_fifo0 : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 39 "fifo0_st" =
    packRxFifo (stepChip s true ui uio).fifo0 := by
  rw [step_regs, N_fifo0, R_fifo0_next hR, sc_fifo0]; rfl
theorem F_fifo1 : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 39 "fifo1_st" =
    packRxFifo (stepChip s true ui uio).fifo1 := by
  rw [step_regs, N_fifo1, R_fifo1_next hR, sc_fifo1]; rfl
theorem F_fifo2 : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 39 "fifo2_st" =
    packRxFifo (stepChip s true ui uio).fifo2 := by
  rw [step_regs, N_fifo2, R_fifo2_next hR, sc_fifo2]; rfl
theorem F_fifo3 : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 39 "fifo3_st" =
    packRxFifo (stepChip s true ui uio).fifo3 := by
  rw [step_regs, N_fifo3, R_fifo3_next hR, sc_fifo3]; rfl

macro "cfg_field" ah:ident op:term : tactic => `(tactic|
  (cases hc : Sig.cfgMode ui
   · rw [stepChip_run s ui uio hc]; simp
   · rw [stepChip_cfg s ui uio hc]
     cases hw : Sig.wordDone s ui <;>
       cases ho : (BitVec.extractLsb' 28 4 (Sig.shifted s ui) == $op) <;>
       simp [hw, ho, $ah:ident, Sig.op]))

theorem F_laneEn : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 4 "lane_en" =
    (stepChip s true ui uio).laneEn := by
  rw [step_regs, N_laneEn]
  rw [commitOp_eq, commitOp_eq]
  rw [R_cfg_commit hR, R_cfg_opcode hR, R_cfg_next_w hR, R_lane_en hR, R_ver_allow hR, hR.laneEn,
    show ∀ l : BitVec 2, sel4 l 1#4 2#4 4#4 8#4 = laneBit l from fun _ => rfl]
  cases hc : Sig.cfgMode ui
  · rw [stepChip_run s ui uio hc]; simp
  · rw [stepChip_cfg s ui uio hc]
    cases hw : Sig.wordDone s ui <;>
      cases ho1 : (BitVec.extractLsb' 28 4 (Sig.shifted s ui) == 1#4) <;>
      cases ho2 : (BitVec.extractLsb' 28 4 (Sig.shifted s ui) == 2#4) <;>
      simp [hw, ho1, ho2, AH_laneEn, Sig.op]
theorem F_bypass : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bits "bypass" =
    (stepChip s true ui uio).bypass := by
  rw [step_regs, N_bypass]
  rw [commitOp_eq]
  rw [R_cfg_commit hR, R_cfg_opcode hR, R_cfg_next_w hR, R_bypass hR, hR.bypass]
  cfg_field AH_bypass 10#4
theorem F_rbStatus : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bits "rb_status" =
    (stepChip s true ui uio).rbStatus := by
  rw [step_regs, N_rbStatus]
  rw [commitOp_eq]
  rw [R_cfg_commit hR, R_cfg_opcode hR, R_cfg_next_w hR, hR.rbStatus]
  cfg_field AH_rbStatus 7#4

macro "ck_cases" : tactic => `(tactic|
  (simp only [imemWrite, Sig.op, sel4]
   by_cases hc : Sig.cfgMode ui = true <;> by_cases hw : Sig.wordDone s ui = true <;>
     by_cases ho : (BitVec.extractLsb' 28 4 (Sig.shifted s ui) == 1#4) = true <;>
     by_cases hl0 : BitVec.extractLsb' 24 2 (Sig.shifted s ui) = 0#2 <;>
     by_cases hl1 : BitVec.extractLsb' 24 2 (Sig.shifted s ui) = 1#2 <;>
     by_cases hl2 : BitVec.extractLsb' 24 2 (Sig.shifted s ui) = 2#2 <;>
     simp_all <;> (split <;> rfl)))

theorem F_ck0 : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 21 "ck0_st" =
    packCk (stepChip s true ui uio).ck0 := by
  rw [step_regs, N_ck0, commitOp_eq, R_cfg_commit hR, R_cfg_opcode hR, R_cfg_next_w hR, R_ver_next hR,
    R_ck0_st hR, hR.ck0, sc_ck0]
  ck_cases
theorem F_ck1 : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 21 "ck1_st" =
    packCk (stepChip s true ui uio).ck1 := by
  rw [step_regs, N_ck1, commitOp_eq, R_cfg_commit hR, R_cfg_opcode hR, R_cfg_next_w hR, R_ver_next hR,
    R_ck1_st hR, hR.ck1, sc_ck1]
  ck_cases
theorem F_ck2 : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 21 "ck2_st" =
    packCk (stepChip s true ui uio).ck2 := by
  rw [step_regs, N_ck2, commitOp_eq, R_cfg_commit hR, R_cfg_opcode hR, R_cfg_next_w hR, R_ver_next hR,
    R_ck2_st hR, hR.ck2, sc_ck2]
  ck_cases
theorem F_ck3 : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 21 "ck3_st" =
    packCk (stepChip s true ui uio).ck3 := by
  rw [step_regs, N_ck3, commitOp_eq, R_cfg_commit hR, R_cfg_opcode hR, R_cfg_next_w hR, R_ver_next hR,
    R_ck3_st hR, hR.ck3, sc_ck3]
  ck_cases
theorem F_rbLane : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 2 "rb_lane" =
    (stepChip s true ui uio).rbLane := by
  rw [step_regs, N_rbLane]
  rw [commitOp_eq]
  rw [R_cfg_commit hR, R_cfg_opcode hR, R_cfg_next_w hR, hR.rbLane]
  cfg_field AH_rbLane 7#4
theorem F_streamEn : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bits "stream_en" =
    (stepChip s true ui uio).streamEn := by
  rw [step_regs, N_streamEn]
  rw [commitOp_eq]
  rw [R_cfg_commit hR, R_cfg_opcode hR, R_cfg_next_w hR, hR.streamEn]
  cfg_field AH_streamEn 8#4
theorem F_outSel : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 64 "out_sel64" =
    (stepChip s true ui uio).outSel64 := by
  rw [step_regs, N_outSel]
  rw [commitOp_eq]
  rw [R_cfg_commit hR, R_cfg_opcode hR, R_cfg_next_w hR, R_out_sel hR, hR.outSel, ← setSel64_rtl]
  cfg_field AH_outSel 3#4
theorem F_inSel : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 64 "in_sel64" =
    (stepChip s true ui uio).inSel64 := by
  rw [step_regs, N_inSel]
  rw [commitOp_eq]
  rw [R_cfg_commit hR, R_cfg_opcode hR, R_cfg_next_w hR, R_in_sel hR, hR.inSel, ← setSel64_rtl]
  cfg_field AH_inSel 4#4

theorem F_cfgPrev : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bits "cfg_prev_clk" =
    (stepChip s true ui uio).cfgPrevClk := by
  rw [step_regs, N_cfgPrev, R_spi_active hR, R_cfg_sclk, sc_prev]
  rfl


theorem F_cfgShift : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 31 "cfg_shift" =
    BitVec.extractLsb' 0 31 (stepChip s true ui uio).cfgShift := by
  rw [step_regs, N_cfgShift, R_word_done hR, R_cfg_rising hR, R_cfg_bit_cnt hR, R_cfg_next_w hR,
    R_spi_active hR, hR.cfgShift, sc_shift]
  simp only [nextShift, Sig.wordDone, Sig.rising]
  by_cases hA : Sig.spiActive s ui = true <;> by_cases hB : Sig.cfgSclk ui = true <;>
    by_cases hC : s.cfgPrevClk = true <;> by_cases hD : (s.cfgBitCnt == 31#5) = true <;>
    simp [hA, hB, hC, hD]

theorem F_cfgCnt : (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 5 "cfg_bit_cnt" =
    (stepChip s true ui uio).cfgBitCnt := by
  rw [step_regs, N_cfgCnt, R_word_done hR, R_cfg_rising hR, R_cfg_bit_cnt hR, R_spi_active hR, hR.cfgCnt,
    sc_cnt]
  simp only [nextCnt, Sig.wordDone, Sig.rising]
  by_cases hA : Sig.spiActive s ui = true <;> by_cases hB : Sig.cfgSclk ui = true <;>
    by_cases hC : s.cfgPrevClk = true <;> by_cases hD : (s.cfgBitCnt == 31#5) = true <;>
    simp [hA, hB, hC, hD]

end StepFields

/-! ### Instruction memories after one cycle -/

theorem idx_beq (a : Nat) (ha : a < 64) (x : BitVec 6) :
    (a == x.toNat % 2 ^ 6) = (BitVec.ofNat 6 a == x) := by
  have hx : x.toNat < 2 ^ 6 := x.isLt
  rw [Nat.mod_eq_of_lt hx]
  by_cases h : a = x.toNat
  · subst h; simp
  · have hne : BitVec.ofNat 6 a ≠ x := by
      intro e
      apply h
      rw [← e, BitVec.toNat_ofNat]
      omega
    rw [show (a == x.toNat) = false by simpa using h, show (BitVec.ofNat 6 a == x) = false by simpa using hne]

section StepMems
variable {s : ChipState} {m : ModState} (hR : Rel s m) (ui uio : BitVec 8)
include hR

theorem imem_cond (k : BitVec 2) :
    ((RR m ui uio).bits "cfg_commit" && ((RR m ui uio).bvs 4 "cfg_opcode" == 1#4) &&
      (BitVec.extractLsb' 24 2 ((RR m ui uio).bvs 32 "cfg_next_w") == k)) = imemWrite s ui k := by
  rw [R_cfg_commit hR, R_cfg_opcode hR, R_cfg_next_w hR]
  rfl

macro "imem_field" hd:term "," hm:term "," hsz:term "," hsc:term "," k:term : tactic => `(tactic|
  (intro a ha
   rw [imem_next_ex m ui uio _ _ $hd, imem_cond hR, R_cfg_next_w hR, $hsc:term]
   by_cases hw : imemWrite s ui $k = true
   · simp only [hw, ↓reduceIte]
     rw [readIMem_writeIMem _ $hsz, idx_beq a ha]
     by_cases he : (BitVec.ofNat 6 a == BitVec.extractLsb' 16 6 (Sig.shifted s ui)) = true
     · simp [he]
     · simp only [he, Bool.false_eq_true, ↓reduceIte]; exact $hm a ha
   · simp only [hw, Bool.false_eq_true, ↓reduceIte]; exact $hm a ha))

theorem F_imem0 : ∀ a, a < 64 → ((stepDesign plumbDesign m (inEnvOf ui uio)).1.mems "imem0").data a =
    (readIMem (stepChip s true ui uio).imem0 (BitVec.ofNat 6 a)).toNat := by
  imem_field imem_decl0, hR.imem0, hR.size0, sc_imem0, 0#2
theorem F_imem1 : ∀ a, a < 64 → ((stepDesign plumbDesign m (inEnvOf ui uio)).1.mems "imem1").data a =
    (readIMem (stepChip s true ui uio).imem1 (BitVec.ofNat 6 a)).toNat := by
  imem_field imem_decl1, hR.imem1, hR.size1, sc_imem1, 1#2
theorem F_imem2 : ∀ a, a < 64 → ((stepDesign plumbDesign m (inEnvOf ui uio)).1.mems "imem2").data a =
    (readIMem (stepChip s true ui uio).imem2 (BitVec.ofNat 6 a)).toNat := by
  imem_field imem_decl2, hR.imem2, hR.size2, sc_imem2, 2#2
theorem F_imem3 : ∀ a, a < 64 → ((stepDesign plumbDesign m (inEnvOf ui uio)).1.mems "imem3").data a =
    (readIMem (stepChip s true ui uio).imem3 (BitVec.ofNat 6 a)).toNat := by
  imem_field imem_decl3, hR.imem3, hR.size3, sc_imem3, 3#2

theorem F_size0 : (stepChip s true ui uio).imem0.size = 64 := by
  rw [sc_imem0]; split <;> simp [writeIMem_size, hR.size0]
theorem F_size1 : (stepChip s true ui uio).imem1.size = 64 := by
  rw [sc_imem1]; split <;> simp [writeIMem_size, hR.size1]
theorem F_size2 : (stepChip s true ui uio).imem2.size = 64 := by
  rw [sc_imem2]; split <;> simp [writeIMem_size, hR.size2]
theorem F_size3 : (stepChip s true ui uio).imem3.size = 64 := by
  rw [sc_imem3]; split <;> simp [writeIMem_size, hR.size3]

end StepMems

/-! ## Headline theorems -/

/-- **One-cycle refinement (state).** If the `PlumbCore` state is related to a spec state, one RTL
    clock edge on inputs `(ui, uio)` leads to a state related to one `stepChip` step with `rst_n = 1`. -/
theorem chip_step_rel {s : ChipState} {m : ModState} (hR : Rel s m) (ui uio : BitVec 8) :
    Rel (stepChip s true ui uio) (stepDesign plumbDesign m (inEnvOf ui uio)).1 :=
  { lane0 := F_lane0 hR ui uio, lane1 := F_lane1 hR ui uio, lane2 := F_lane2 hR ui uio,
    lane3 := F_lane3 hR ui uio, codec := F_codec hR ui uio, inSel := F_inSel hR ui uio,
    outSel := F_outSel hR ui uio, laneEn := F_laneEn hR ui uio, fifo0 := F_fifo0 hR ui uio,
    fifo1 := F_fifo1 hR ui uio, fifo2 := F_fifo2 hR ui uio, fifo3 := F_fifo3 hR ui uio,
    rbLane := F_rbLane hR ui uio, streamEn := F_streamEn hR ui uio, cfgPrev := F_cfgPrev hR ui uio,
    cfgShift := F_cfgShift hR ui uio, cfgCnt := F_cfgCnt hR ui uio,
    imem0 := F_imem0 hR ui uio, imem1 := F_imem1 hR ui uio, imem2 := F_imem2 hR ui uio,
    imem3 := F_imem3 hR ui uio, size0 := F_size0 hR ui uio, size1 := F_size1 hR ui uio,
    size2 := F_size2 hR ui uio, size3 := F_size3 hR ui uio,
    ck0 := F_ck0 hR ui uio, ck1 := F_ck1 hR ui uio, ck2 := F_ck2 hR ui uio, ck3 := F_ck3 hR ui uio,
    bypass := F_bypass hR ui uio, rbStatus := F_rbStatus hR ui uio }

/-! ### The serializer register and the pins -/

/-- RTL state `m` holds the chip-with-serializer state `S`: `Rel` for the chip, and the
    serializer register `eth_st` is `S.eth`. -/
structure RelEth (S : ChipStateEth) (m : ModState) : Prop where
  chip : Rel S.chip m
  eth  : m.regs.bvs 83 "eth_st" = S.eth

theorem F_eth {s : ChipState} {m : ModState} (hR : Rel s m) (ui uio : BitVec 8) {e : BitVec 83}
    (hE : m.regs.bvs 83 "eth_st" = e) :
    (stepDesign plumbDesign m (inEnvOf ui uio)).1.regs.bvs 83 "eth_st" = ethTxNext s e ui := by
  rw [step_regs, N_eth, R_eth_next hR ui uio hE]

/-- **One-cycle refinement (state, with the serializer).** -/
theorem chip_step_rel_eth {S : ChipStateEth} {m : ModState} (hR : RelEth S m) (ui uio : BitVec 8) :
    RelEth (stepChipEth S true ui uio) (stepDesign plumbDesign m (inEnvOf ui uio)).1 :=
  { chip := chip_step_rel hR.chip ui uio, eth := F_eth hR.chip ui uio hR.eth }

/-- **One-cycle refinement (outputs).** From related states, the RTL's `uo_out`, `uio_out` and
    `uio_oe` this cycle are `chipOutputsEth` of the spec state, with `cfg_mode = ui_in[7]`. -/
theorem chip_step_outputs {S : ChipStateEth} {m : ModState} (hR : RelEth S m) (ui uio : BitVec 8) :
    (stepDesign plumbDesign m (inEnvOf ui uio)).2.bvs 8 "uo_out" = (chipOutputsEth S (Sig.cfgMode ui)).uoOut ∧
    (stepDesign plumbDesign m (inEnvOf ui uio)).2.bvs 8 "uio_out" = (chipOutputsEth S (Sig.cfgMode ui)).uioOut ∧
    (stepDesign plumbDesign m (inEnvOf ui uio)).2.bvs 8 "uio_oe" = (chipOutputsEth S (Sig.cfgMode ui)).uioOe := by
  rw [stepDesign_eq, stepModule_out]
  exact Plumb.Proofs.plumbCore_outputs_eq_spec_eth S (Sig.cfgMode ui) (RR m ui uio) (R_cfg_mode ui uio)
    (R_rb_lane hR.chip ui uio) (R_lane0_st hR.chip ui uio) (R_lane1_st hR.chip ui uio)
    (R_lane2_st hR.chip ui uio) (R_lane3_st hR.chip ui uio) (R_out hR.chip ui uio hR.eth)
    (R_oe hR.chip ui uio hR.eth)
    (R_rb_status hR.chip ui uio) (R_ver_status hR.chip ui uio)

/-! ## Reset state and all cycles -/

theorem find_core : plumbDesign.findModule "PlumbCore" = some plumbCoreMod := rfl

theorem init_design_eq : initDesignState plumbDesign = initModState 9 plumbDesign.findModule plumbCoreMod := by
  unfold initDesignState
  rw [show plumbDesign.top = "PlumbCore" from rfl, find_core]
  rfl

theorem init_regs : (initDesignState plumbDesign).regs =
    plumbCoreMod.regs.foldl (fun env r => env.setVal (t := r.ty) r.name r.init) HEnv.empty := by
  rw [init_design_eq]
  rfl

theorem initModState_mems (f : Nat) (lk : String → Option HModule) (md : HModule) (n : String) (mem : MemDecl)
    (hf : md.mems.find? (fun (x : MemDecl) => x.name == n) = some mem) (hi : mem.initData = #[]) (a : Nat) :
    ((initModState f lk md).mems n).data a = 0 := by
  cases f <;> simp [initModState, ModState.mems, hf, hi]

theorem init_mem_data (n : String) (a : Nat) (hn : n = "imem0" ∨ n = "imem1" ∨ n = "imem2" ∨ n = "imem3") :
    ((initDesignState plumbDesign).mems n).data a = 0 := by
  rw [init_design_eq]
  rcases hn with rfl | rfl | rfl | rfl <;> exact initModState_mems _ _ _ _ _ rfl rfl a

theorem readIMem_empty (p : BitVec 6) : readIMem emptyIMem p = 0#16 := by
  have hp : p.toNat < 64 := p.isLt
  simp [readIMem, emptyIMem, Array.getD, hp]

macro "init_simp" : tactic => `(tactic|
  (rw [init_regs]
   simp only [plumbCoreMod, List.foldl, HEnv.setVal]
   lookup_simp
   try first | rfl | decide))

theorem init_rel : Rel {} (initDesignState plumbDesign) where
  lane0 := by init_simp
  lane1 := by init_simp
  lane2 := by init_simp
  lane3 := by init_simp
  codec := by init_simp
  inSel := by init_simp
  outSel := by init_simp
  laneEn := by init_simp
  fifo0 := by init_simp
  fifo1 := by init_simp
  fifo2 := by init_simp
  fifo3 := by init_simp
  rbLane := by init_simp
  streamEn := by init_simp
  cfgPrev := by init_simp
  cfgShift := by init_simp
  cfgCnt := by init_simp
  imem0 := fun a _ => by rw [init_mem_data _ _ (by simp), readIMem_empty]; rfl
  imem1 := fun a _ => by rw [init_mem_data _ _ (by simp), readIMem_empty]; rfl
  imem2 := fun a _ => by rw [init_mem_data _ _ (by simp), readIMem_empty]; rfl
  imem3 := fun a _ => by rw [init_mem_data _ _ (by simp), readIMem_empty]; rfl
  size0 := by decide
  size1 := by decide
  size2 := by decide
  size3 := by decide
  ck0 := by init_simp
  ck1 := by init_simp
  ck2 := by init_simp
  ck3 := by init_simp
  bypass := by init_simp
  rbStatus := by init_simp

/-- The spec chip after a stream of `(ui_in, uio_in)` cycles with `rst_n = 1`. -/
noncomputable def specRun (s : ChipState) : List (BitVec 8 × BitVec 8) → ChipState
  | [] => s
  | (ui, uio) :: rest => specRun (stepChip s true ui uio) rest

/-- The `PlumbCore` RTL state after the same stream of cycles. -/
noncomputable def rtlRun (m : ModState) : List (BitVec 8 × BitVec 8) → ModState
  | [] => m
  | (ui, uio) :: rest => rtlRun (stepDesign plumbDesign m (inEnvOf ui uio)).1 rest

theorem run_rel {s : ChipState} {m : ModState} (hR : Rel s m) (ins : List (BitVec 8 × BitVec 8)) :
    Rel (specRun s ins) (rtlRun m ins) := by
  induction ins generalizing s m with
  | nil => exact hR
  | cons x rest ih =>
    obtain ⟨ui, uio⟩ := x
    rw [specRun.eq_2, rtlRun.eq_2]
    exact ih (chip_step_rel hR ui uio)

theorem init_rel_eth : RelEth {} (initDesignState plumbDesign) where
  chip := init_rel
  eth  := by init_simp

/-- The chip with its serializer after a stream of `(ui_in, uio_in)` cycles with `rst_n = 1`. -/
noncomputable def specRunEth (S : ChipStateEth) : List (BitVec 8 × BitVec 8) → ChipStateEth
  | [] => S
  | (ui, uio) :: rest => specRunEth (stepChipEth S true ui uio) rest

theorem specRunEth_chip (S : ChipStateEth) (ins : List (BitVec 8 × BitVec 8)) :
    (specRunEth S ins).chip = specRun S.chip ins := by
  induction ins generalizing S with
  | nil => rfl
  | cons x rest ih => obtain ⟨ui, uio⟩ := x; exact ih _

theorem run_rel_eth {S : ChipStateEth} {m : ModState} (hR : RelEth S m)
    (ins : List (BitVec 8 × BitVec 8)) : RelEth (specRunEth S ins) (rtlRun m ins) := by
  induction ins generalizing S m with
  | nil => exact hR
  | cons x rest ih =>
    obtain ⟨ui, uio⟩ := x
    rw [specRunEth.eq_2, rtlRun.eq_2]
    exact ih (chip_step_rel_eth hR ui uio)

/-- **Whole-chip refinement (state).** After any input stream with `rst_n = 1`, the `PlumbCore` RTL
    started from reset is related to `stepChipEth` (the chip, `stepChip`, plus its 10BASE-T
    serializer) started from reset: every register, including the serializer's. -/
theorem chip_refines (ins : List (BitVec 8 × BitVec 8)) :
    RelEth (specRunEth {} ins) (rtlRun (initDesignState plumbDesign) ins) :=
  run_rel_eth init_rel_eth ins

/-- **Whole-chip refinement (outputs).** After any input stream with `rst_n = 1`, on the next cycle's
    inputs `(ui, uio)` the RTL drives `uo_out`, `uio_out`, `uio_oe` exactly as `chipOutputsEth` of the
    spec state, with `cfg_mode = ui_in[7]`. -/
theorem chip_outputs_refine (ins : List (BitVec 8 × BitVec 8)) (ui uio : BitVec 8) :
    let o := (stepDesign plumbDesign (rtlRun (initDesignState plumbDesign) ins) (inEnvOf ui uio)).2
    let c := chipOutputsEth (specRunEth {} ins) (BitVec.extractLsb' 7 1 ui == 1#1)
    o.bvs 8 "uo_out" = c.uoOut ∧ o.bvs 8 "uio_out" = c.uioOut ∧ o.bvs 8 "uio_oe" = c.uioOe :=
  chip_step_outputs (chip_refines ins) ui uio
end Plumb.Proofs.Chip
