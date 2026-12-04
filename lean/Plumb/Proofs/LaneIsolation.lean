import Std.Tactic.BVDecide
import Plumb.Spec.System
import Plumb.Firmware.Run
import Plumb.Proofs.ChipFirmware
import Plumb.Proofs.ExactTiming

/-!
# Lane timing isolation for every program (`Plumb.Proofs.LaneIsolation`)

Quantified over every program in every lane, on the whole-chip model `stepChip` while the chip is
in run mode (`ui_in[7] = 0`).

**What connects the lanes.** Reading `stepChip`, the only paths from one lane into another are:

* the **event crossbar**: every lane sees `evtBus = evt0 | evt1 | evt2 | evt3`, read only by
  `WAITEVT`;
* the **shared codec**: one `CodecState`, stepped by the lowest-index lane executing `CODEC`;
  every lane is handed that one response, read only by `CODEC`.

Everything else a lane touches is its own or comes from outside the lanes: its core registers,
its instruction memory, its enable bit, its host RX FIFO (pushed only by the host SPI stream,
popped only by its own `HOST_RX`), and its four input pins through the input crossbar (set only by
the host). The output crossbar reads all lanes but feeds no lane.

**Results.**

* `stepChip_local` (factorization): lane `i`'s next local state (`LaneLocal`: core, imem, FIFO,
  enable) is `stepLocal` — one function, the same for all four lanes — of its current local state
  and its environment `laneEnv i` (routed pins, event bus, codec response, host push).
* `lane_trajectory`: hence its whole trajectory is `runLocal` of its initial local state and the
  environment stream.
* `lane_noninterference`: two runs whose lane-`i` environments agree on *what lane `i` reads that
  cycle* (`EnvAgree`: pins and host pushes always, the event bus only on `WAITEVT` cycles, the codec
  response only on `CODEC` cycles) give lane `i` identical states on every cycle, whatever the other
  lanes' programs and states.
* `lane_noninterference_same_inputs`: the same, on one input stream, with the pin/host part
  discharged.
* `lane_isolated_without_shared`: if lane `i`'s program has no `CODEC` and no `WAITEVT`, lane `i` is
  independent of the other lanes entirely.
* Codec collisions: `sharedCodec_winner` (the lowest issuing lane is served), `codec_collision`
  (a losing lane's request is dropped and it receives the winner's response), `codec_never_stalls`
  (`CODEC` always retires in one cycle, so a collision changes data, never timing).
* `pin_from_lane`: a physical output pin routed from lane `i` depends only on lane `i`.
* `chip_block_exact_timing`: `ExactTiming.block_exact_timing` for any lane of the chip.

Not covered here: configuration-mode cycles (`ui_in[7] = 1`), during which all lanes are paused and
the host may rewrite instruction memories, enables, crossbars, or soft-reset every lane at once.
-/

namespace Plumb.Proofs.LaneIsolation

open Plumb.Spec Plumb.Firmware Plumb.Proofs

/-! ## Lane `i` of the chip -/

/-- Lane `i`'s core state. -/
def laneOf (st : ChipState) : Fin 4 → LaneState
  | 0 => st.lane0 | 1 => st.lane1 | 2 => st.lane2 | 3 => st.lane3

/-- Lane `i`'s instruction memory. -/
def imemOf (st : ChipState) : Fin 4 → IMem
  | 0 => st.imem0 | 1 => st.imem1 | 2 => st.imem2 | 3 => st.imem3

/-- Lane `i`'s host RX FIFO. -/
def fifoOf (st : ChipState) : Fin 4 → RxFifoState
  | 0 => st.fifo0 | 1 => st.fifo1 | 2 => st.fifo2 | 3 => st.fifo3

/-- Lane `i`'s enable bit. -/
def enOf (st : ChipState) : Fin 4 → Bool
  | 0 => BitVec.extractLsb' 0 1 st.laneEn == 1#1
  | 1 => BitVec.extractLsb' 1 1 st.laneEn == 1#1
  | 2 => BitVec.extractLsb' 2 1 st.laneEn == 1#1
  | 3 => BitVec.extractLsb' 3 1 st.laneEn == 1#1

theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨n + 4, h⟩ => absurd h (by omega)

/-- Lane `i`'s nibble of a 16-bit logical bus. -/
def nib (v : BitVec 16) : Fin 4 → BitVec 4
  | 0 => BitVec.extractLsb' 0 4 v | 1 => BitVec.extractLsb' 4 4 v
  | 2 => BitVec.extractLsb' 8 4 v | 3 => BitVec.extractLsb' 12 4 v

/-- Lane index as the 2-bit host-command lane field. -/
def laneIdx : Fin 4 → BitVec 2
  | 0 => 0#2 | 1 => 1#2 | 2 => 2#2 | 3 => 3#2

/-! ## The shared resources of one run-mode cycle (the same expressions `stepChip` uses) -/

/-- Instruction lane `i` fetches this cycle. -/
def instOf (st : ChipState) (i : Fin 4) : BitVec 16 := readIMem (imemOf st i) (laneOf st i).pc

/-- Lane `i`'s request to the shared codec: (issues?, cmd, data = reg[rd], bit = carry). -/
def codecReq (st : ChipState) (i : Fin 4) : Bool × BitVec 4 × BitVec 8 × BitVec 1 :=
  laneCodecReq (enOf st i) (laneOf st i) (instOf st i)

/-- The shared codec's step on a run-mode cycle: lowest issuing lane wins (`stepChip`'s arbiter). -/
def sharedCodec (st : ChipState) : CodecState × CodecResp :=
  let (v0, c0, d0, b0) := codecReq st 0
  let (v1, c1, d1, b1) := codecReq st 1
  let (v2, c2, d2, b2) := codecReq st 2
  let (v3, c3, d3, b3) := codecReq st 3
  stepCodec (v0 || v1 || v2 || v3) st.codec
    (if v0 then c0 else if v1 then c1 else if v2 then c2 else c3)
    (if v0 then d0 else if v1 then d1 else if v2 then d2 else d3)
    (if v0 then b0 else if v1 then b1 else if v2 then b2 else b3)

/-- The OR-ed event bus every lane sees. -/
def evtBusOf (st : ChipState) : BitVec 4 :=
  eventXbar st.lane0.evtOut st.lane1.evtOut st.lane2.evtOut st.lane3.evtOut

/-! ## What lane `i` depends on -/

/-- Everything that reaches lane `i` (its core, its instruction memory, its FIFO) from outside
    it on one run-mode cycle. -/
structure LaneEnv where
  /-- the four input pins the input crossbar routes to lane `i` -/
  inPin    : BitVec 4
  /-- the event bus (OR of all lanes' `evtOut`): **a cross-lane channel** -/
  evtIn    : BitVec 4
  /-- the shared codec's response: **a cross-lane channel** -/
  cresp    : CodecResp
  /-- the host pushes a byte into lane `i`'s FIFO this cycle (SPI stream, command `0x5`) -/
  push     : Bool
  pushData : BitVec 8

/-- The environment the chip presents to lane `i` on a run-mode cycle with inputs `(ui, uio)`. -/
def laneEnv (i : Fin 4) (st : ChipState) (ui uio : BitVec 8) : LaneEnv :=
  let cfgSclk   := BitVec.extractLsb' 6 1 ui == 1#1
  let cfgMosi   := BitVec.extractLsb' 5 1 ui
  let spiActive := false || st.streamEn
  let rising    := spiActive && cfgSclk && !st.cfgPrevClk
  let shifted : BitVec 32 := (BitVec.extractLsb' 0 31 st.cfgShift) ++ cfgMosi
  let wordDone  := rising && (st.cfgBitCnt == 31#5)
  let pushCommit := wordDone && (BitVec.extractLsb' 28 4 shifted == 0x5#4)
  { inPin    := nib (route16Fast (uio ++ ui) st.inSel64) i
    evtIn    := evtBusOf st
    cresp    := (sharedCodec st).2
    push     := pushCommit && (BitVec.extractLsb' 24 2 shifted == laneIdx i)
    pushData := BitVec.extractLsb' 0 8 shifted }

/-- Lane `i`'s local state: its core registers, its instruction memory, its host RX FIFO and its
    enable bit. Nothing else on the chip belongs to lane `i`. -/
structure LaneLocal where
  lane : LaneState
  imem : IMem
  fifo : RxFifoState
  en   : Bool

def localOf (st : ChipState) (i : Fin 4) : LaneLocal :=
  ⟨laneOf st i, imemOf st i, fifoOf st i, enOf st i⟩

/-- **One lane, one cycle, as a function of its own state and its environment only.** The same
    function for all four lanes. -/
def stepLocal (v : LaneLocal) (e : LaneEnv) : LaneLocal :=
  let inst := readIMem v.imem v.lane.pc
  { lane := stepLane v.en v.lane inst e.inPin e.evtIn (rxFifoHead v.fifo) (rxFifoValid v.fifo) e.cresp
    imem := v.imem
    fifo := stepRxFifo v.fifo e.push e.pushData
      (v.en && (v.lane.delay == 0#8) && (BitVec.extractLsb' 12 4 inst == Op.HOST_IO) &&
        (BitVec.extractLsb' 8 2 inst == 1#2))
    en   := v.en }

theorem cfg_false {ui : BitVec 8} (h : runMode ui) : (BitVec.extractLsb' 7 1 ui == 1#1) = false := by
  unfold runMode at h; rw [h]; decide

/-- **Factorization.** On every run-mode cycle, lane `i`'s next local state is `stepLocal` of its
    current local state and the environment `laneEnv i` — for each of the four lanes. -/
theorem stepChip_local (i : Fin 4) (st : ChipState) (ui uio : BitVec 8) (h : runMode ui) :
    localOf (stepChip st true ui uio) i = stepLocal (localOf st i) (laneEnv i st ui uio) := by
  revert i
  apply fin4_cases <;>
  · simp only [stepChip, cfg_false h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl

/-! ## When a lane actually reads the cross-lane channels -/

/-- The lane executes `WAITEVT` this cycle (enabled, no pending delay, opcode `0xD`): the only
    instruction that reads the event bus. -/
def readsEvt (v : LaneLocal) : Bool :=
  v.en && (v.lane.delay == 0#8) && (BitVec.extractLsb' 12 4 (readIMem v.imem v.lane.pc) == Op.WAITEVT)

/-- The lane executes `CODEC` this cycle: the only instruction that reads the codec response. -/
def issuesCodec (v : LaneLocal) : Bool :=
  v.en && (v.lane.delay == 0#8) && (BitVec.extractLsb' 12 4 (readIMem v.imem v.lane.pc) == Op.CODEC)

theorem stepLane_evt_irrel (en : Bool) (s : LaneState) (inst : BitVec 16) (inPin e e' : BitVec 4)
    (hr : BitVec 8) (hv : BitVec 1) (c : CodecResp)
    (h : (en && (s.delay == 0#8) && (BitVec.extractLsb' 12 4 inst == Op.WAITEVT)) = false) :
    stepLane en s inst inPin e hr hv c = stepLane en s inst inPin e' hr hv c := by
  cases en
  · simp [stepLane]
  · by_cases hd : s.delay = 0#8
    · have hop : (BitVec.extractLsb' 12 4 inst == Op.WAITEVT) = false := by simpa [hd] using h
      simp only [stepLane, hd, hop, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · have : (s.delay != 0#8) = true := by simpa using hd
      simp [stepLane, this]

theorem stepLane_codec_irrel (en : Bool) (s : LaneState) (inst : BitVec 16) (inPin e : BitVec 4)
    (hr : BitVec 8) (hv : BitVec 1) (c c' : CodecResp)
    (h : (en && (s.delay == 0#8) && (BitVec.extractLsb' 12 4 inst == Op.CODEC)) = false) :
    stepLane en s inst inPin e hr hv c = stepLane en s inst inPin e hr hv c' := by
  cases en
  · simp [stepLane]
  · by_cases hd : s.delay = 0#8
    · have hop : (BitVec.extractLsb' 12 4 inst == Op.CODEC) = false := by simpa [hd] using h
      simp only [stepLane, hd, hop, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · have : (s.delay != 0#8) = true := by simpa using hd
      simp [stepLane, this]

theorem stepRxFifo_nopush (f : RxFifoState) (d d' : BitVec 8) (pop : Bool) :
    stepRxFifo f false d pop = stepRxFifo f false d' pop := by
  simp [stepRxFifo]

/-- Two environments agree **on everything lane state `v` reads this cycle**: the routed input pins
    and the host's FIFO push always; the event bus only if the lane executes `WAITEVT`; the codec
    response only if it executes `CODEC`. -/
def EnvAgree (v : LaneLocal) (e e' : LaneEnv) : Prop :=
  e.inPin = e'.inPin ∧ e.push = e'.push ∧ (e.push = true → e.pushData = e'.pushData) ∧
  (readsEvt v = true → e.evtIn = e'.evtIn) ∧ (issuesCodec v = true → e.cresp = e'.cresp)

theorem stepLocal_congr (v : LaneLocal) (e e' : LaneEnv) (h : EnvAgree v e e') :
    stepLocal v e = stepLocal v e' := by
  obtain ⟨hpin, hpush, hdata, hevt, hcod⟩ := h
  unfold stepLocal
  have hlane : stepLane v.en v.lane (readIMem v.imem v.lane.pc) e.inPin e.evtIn (rxFifoHead v.fifo)
      (rxFifoValid v.fifo) e.cresp = stepLane v.en v.lane (readIMem v.imem v.lane.pc) e'.inPin e'.evtIn
      (rxFifoHead v.fifo) (rxFifoValid v.fifo) e'.cresp := by
    rw [hpin]
    cases hE : readsEvt v
    · rw [stepLane_evt_irrel _ _ _ _ e.evtIn e'.evtIn _ _ _ (by simpa [readsEvt] using hE)]
      cases hC : issuesCodec v
      · exact stepLane_codec_irrel _ _ _ _ _ _ _ _ _ (by simpa [issuesCodec] using hC)
      · rw [hcod hC]
    · rw [hevt hE]
      have hC : issuesCodec v = false := by
        simp only [readsEvt, Bool.and_eq_true, beq_iff_eq] at hE
        simp [issuesCodec, hE.2, Op.WAITEVT, Op.CODEC]
      exact stepLane_codec_irrel _ _ _ _ _ _ _ _ _ (by simpa [issuesCodec] using hC)
  have hfifo : ∀ pop, stepRxFifo v.fifo e.push e.pushData pop = stepRxFifo v.fifo e'.push e'.pushData pop := by
    intro pop
    cases hp : e.push
    · rw [← hpush, hp]; exact stepRxFifo_nopush _ _ _ _
    · rw [← hpush, hp, hdata hp]
  dsimp only
  rw [hlane, hfifo]

/-! ## Runs -/

/-- Lane-local run: `n` cycles of `stepLocal`, cycle `k` seeing environment `env k`. -/
def runLocal (v : LaneLocal) (env : Nat → LaneEnv) : Nat → LaneLocal
  | 0 => v
  | n + 1 => stepLocal (runLocal v env n) (env n)

theorem chipRun_succ' (ins : Nat → BitVec 8 × BitVec 8) (st : ChipState) (n : Nat) :
    chipRun ins st (n + 1) = stepChip (chipRun ins st n) true (ins n).1 (ins n).2 := by
  induction n generalizing ins st with
  | zero => rfl
  | succ n ih => rw [chipRun_succ, ih, chipRun_succ]

/-- The environment the chip run presents to lane `i` on cycle `k`. -/
noncomputable def envAt (i : Fin 4) (ins : Nat → BitVec 8 × BitVec 8) (st : ChipState) (k : Nat) :
    LaneEnv :=
  laneEnv i (chipRun ins st k) (ins k).1 (ins k).2

/-- **Lane `i`'s trajectory is a function of its own initial state and its environment.** While the
    chip stays in run mode, lane `i`'s local state (core registers — `pc`, `delay`, `r0..r3`,
    `outPin`, `outOe`, `evtOut`, `carry`, `hostTx`, … — instruction memory, FIFO, enable) after `n`
    cycles is `runLocal` of its initial local state and the environment stream: routed input pins,
    event bus, codec response, host pushes. No other part of the chip state appears. -/
theorem lane_trajectory (i : Fin 4) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState) (n : Nat) :
    localOf (chipRun ins st n) i = runLocal (localOf st i) (envAt i ins st) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chipRun_succ', stepChip_local i _ _ _ (hrun n), ih]; rfl

/-- **Lane timing isolation (non-interference), chip model.** Two run-mode chip runs, with any
    other-lane programs, other-lane states, codec state and crossbar settings, whose lane-`i` local
    states start equal and whose lane-`i` environments agree on every cycle *on what lane `i` reads
    that cycle* (`EnvAgree`: routed input pins and FIFO pushes always, the event bus only on
    `WAITEVT` cycles, the codec response only on `CODEC` cycles), give lane `i` identical local
    states on every cycle. -/
theorem lane_noninterference (i : Fin 4) (insA insB : Nat → BitVec 8 × BitVec 8)
    (hrunA : ∀ k, runMode (insA k).1) (hrunB : ∀ k, runMode (insB k).1)
    (stA stB : ChipState) (h0 : localOf stA i = localOf stB i)
    (henv : ∀ k, EnvAgree (localOf (chipRun insA stA k) i) (envAt i insA stA k) (envAt i insB stB k)) :
    ∀ n, localOf (chipRun insA stA n) i = localOf (chipRun insB stB n) i := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [lane_trajectory i insA hrunA, lane_trajectory i insB hrunB] at ih ⊢
    show stepLocal _ _ = stepLocal _ _
    rw [← ih, ← lane_trajectory i insA hrunA]
    exact stepLocal_congr _ _ _ (henv n)

/-! ## Same pins, same host: only the event bus and the codec cross lanes -/

/-- The host-interface registers that decide what the input crossbar routes and what the SPI
    stream pushes. None of them is written by any lane. -/
def HostAgree (a b : ChipState) : Prop :=
  a.inSel64 = b.inSel64 ∧ a.streamEn = b.streamEn ∧ a.cfgPrevClk = b.cfgPrevClk ∧
  a.cfgShift = b.cfgShift ∧ a.cfgBitCnt = b.cfgBitCnt

theorem hostAgree_step {a b : ChipState} (ui uio : BitVec 8) (h : runMode ui) (hh : HostAgree a b) :
    HostAgree (stepChip a true ui uio) (stepChip b true ui uio) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hh
  simp only [stepChip, cfg_false h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨h1, h2, ?_, ?_, ?_⟩ <;> simp [h2, h3, h4, h5]

theorem hostAgree_run (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    {a b : ChipState} (hh : HostAgree a b) (n : Nat) : HostAgree (chipRun ins a n) (chipRun ins b n) := by
  induction n with
  | zero => exact hh
  | succ n ih => rw [chipRun_succ', chipRun_succ']; exact hostAgree_step _ _ (hrun n) ih

theorem laneEnv_host (i : Fin 4) {a b : ChipState} (ui uio : BitVec 8) (hh : HostAgree a b) :
    (laneEnv i a ui uio).inPin = (laneEnv i b ui uio).inPin ∧
    (laneEnv i a ui uio).push = (laneEnv i b ui uio).push ∧
    (laneEnv i a ui uio).pushData = (laneEnv i b ui uio).pushData := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hh
  simp only [laneEnv, h1, h2, h3, h4, h5]
  simp

/-- **Lane timing isolation, same external inputs.** Two run-mode runs of the chip on the same pin
    and host-SPI input stream, starting from states that agree on lane `i`'s local state and on the
    host-interface registers (input crossbar, SPI shifter, `stream_en`), but that may differ
    arbitrarily everywhere else — the other three lanes' programs and registers, their FIFOs, the
    codec state, the output crossbar, the readback lane. If the event bus agrees on the cycles
    where lane `i` executes `WAITEVT` and the codec response agrees on the cycles where lane `i`
    executes `CODEC`, then lane `i`'s local state (hence its `pc`, `delay`, `outPin`, `outOe`,
    registers, `hostTx`) is identical on every cycle. -/
theorem lane_noninterference_same_inputs (i : Fin 4) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (stA stB : ChipState)
    (h0 : localOf stA i = localOf stB i) (hh : HostAgree stA stB)
    (hevt : ∀ k, readsEvt (localOf (chipRun ins stA k) i) = true →
      evtBusOf (chipRun ins stA k) = evtBusOf (chipRun ins stB k))
    (hcod : ∀ k, issuesCodec (localOf (chipRun ins stA k) i) = true →
      (sharedCodec (chipRun ins stA k)).2 = (sharedCodec (chipRun ins stB k)).2) :
    ∀ n, localOf (chipRun ins stA n) i = localOf (chipRun ins stB n) i := by
  apply lane_noninterference i ins ins hrun hrun stA stB h0
  intro k
  obtain ⟨a, b, c⟩ := laneEnv_host i (ins k).1 (ins k).2 (hostAgree_run ins hrun hh k)
  exact ⟨a, b, fun _ => c, hevt k, hcod k⟩

theorem runLocal_imem (v : LaneLocal) (env : Nat → LaneEnv) (n : Nat) :
    (runLocal v env n).imem = v.imem ∧ (runLocal v env n).en = v.en := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ih

/-- Run mode never changes a lane's instruction memory or enable bit. -/
theorem chipRun_imem (i : Fin 4) (ins : Nat → BitVec 8 × BitVec 8) (hrun : ∀ k, runMode (ins k).1)
    (st : ChipState) (n : Nat) :
    imemOf (chipRun ins st n) i = imemOf st i ∧ enOf (chipRun ins st n) i = enOf st i := by
  have := lane_trajectory i ins hrun st n
  have h1 := congrArg LaneLocal.imem this
  have h2 := congrArg LaneLocal.en this
  exact ⟨h1.trans (runLocal_imem _ _ n).1, h2.trans (runLocal_imem _ _ n).2⟩

/-- Lane `i`'s program contains no `CODEC` and no `WAITEVT` instruction. -/
def NoSharedOps (m : IMem) : Prop :=
  ∀ pc, BitVec.extractLsb' 12 4 (readIMem m pc) ≠ Op.CODEC ∧
        BitVec.extractLsb' 12 4 (readIMem m pc) ≠ Op.WAITEVT

/-- **Corollary: a lane that never uses the shared codec or the event bus is independent of all
    other lanes.** If lane `i`'s program has no `CODEC` and no `WAITEVT` instruction, then on the
    same input stream lane `i`'s local state on every cycle depends only on its own initial local
    state and the host-interface registers: whatever the other three lanes run, whatever state they
    and the codec start in. -/
theorem lane_isolated_without_shared (i : Fin 4) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (stA stB : ChipState)
    (h0 : localOf stA i = localOf stB i) (hh : HostAgree stA stB)
    (hprog : NoSharedOps (imemOf stA i)) :
    ∀ n, localOf (chipRun ins stA n) i = localOf (chipRun ins stB n) i := by
  apply lane_noninterference_same_inputs i ins hrun stA stB h0 hh
  · intro k hk
    have him := (chipRun_imem i ins hrun stA k).1
    simp only [readsEvt, localOf, him, Bool.and_eq_true, beq_iff_eq] at hk
    exact absurd hk.2 (hprog _).2
  · intro k hk
    have him := (chipRun_imem i ins hrun stA k).1
    simp only [issuesCodec, localOf, him, Bool.and_eq_true, beq_iff_eq] at hk
    exact absurd hk.2 (hprog _).1

/-! ## The shared codec: what happens on a same-cycle collision -/

theorem codecReq_fst (st : ChipState) (i : Fin 4) : (codecReq st i).1 = issuesCodec (localOf st i) := rfl

/-- On a run-mode cycle the codec steps as `sharedCodec`, and every lane is handed the same
    response `(sharedCodec st).2`. -/
theorem stepChip_codec (st : ChipState) (ui uio : BitVec 8) (h : runMode ui) :
    (stepChip st true ui uio).codec = (sharedCodec st).1 := by
  simp only [stepChip, cfg_false h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem laneEnv_cresp (i : Fin 4) (st : ChipState) (ui uio : BitVec 8) :
    (laneEnv i st ui uio).cresp = (sharedCodec st).2 := rfl

/-- **Codec arbitration: the lowest issuing lane wins.** If lane `w` executes `CODEC` this cycle and
    no lane with a smaller index does, the shared codec executes exactly lane `w`'s request
    (command, `reg[rd]`, `carry`) against its current state; the requests of higher lanes issuing
    on the same cycle are dropped. -/
theorem sharedCodec_winner (st : ChipState) (w : Fin 4) (hw : issuesCodec (localOf st w) = true)
    (hlow : ∀ j : Fin 4, j < w → issuesCodec (localOf st j) = false) :
    sharedCodec st = stepCodec true st.codec (codecReq st w).2.1 (codecReq st w).2.2.1
      (codecReq st w).2.2.2 := by
  simp only [← codecReq_fst] at hw hlow
  revert w
  apply fin4_cases
  all_goals
    intro hw hlow
    have l0 := hlow 0; have l1 := hlow 1; have l2 := hlow 2
    simp only [sharedCodec]
    rcases q0 : codecReq st 0 with ⟨v0, c0, d0, b0⟩
    rcases q1 : codecReq st 1 with ⟨v1, c1, d1, b1⟩
    rcases q2 : codecReq st 2 with ⟨v2, c2, d2, b2⟩
    rcases q3 : codecReq st 3 with ⟨v3, c3, d3, b3⟩
    simp only [q0, q1, q2, q3] at hw l0 l1 l2 ⊢
    simp_all (config := { decide := true })

/-- No lane issues `CODEC`: the codec steps with `valid = 0`. -/
theorem sharedCodec_idle (st : ChipState) (hnone : ∀ j : Fin 4, issuesCodec (localOf st j) = false) :
    sharedCodec st = stepCodec false st.codec (codecReq st 3).2.1 (codecReq st 3).2.2.1
      (codecReq st 3).2.2.2 := by
  simp only [← codecReq_fst] at hnone
  have l0 := hnone 0; have l1 := hnone 1; have l2 := hnone 2; have l3 := hnone 3
  simp only [sharedCodec]
  rcases q0 : codecReq st 0 with ⟨v0, c0, d0, b0⟩
  rcases q1 : codecReq st 1 with ⟨v1, c1, d1, b1⟩
  rcases q2 : codecReq st 2 with ⟨v2, c2, d2, b2⟩
  rcases q3 : codecReq st 3 with ⟨v3, c3, d3, b3⟩
  simp only [q0, q1, q2, q3] at l0 l1 l2 l3 ⊢
  simp_all

/-- **Same-cycle codec collision, precisely.** If lanes `j < i` both execute `CODEC` on a run-mode
    cycle and `j` is the lowest issuing lane, then: the codec's next state is the result of lane
    `j`'s request alone (lane `i`'s request is never applied), and lane `i` is handed the response
    to lane `j`'s request. Lane `i` is *not* stalled: it still retires its `CODEC` in one cycle
    (`codec_never_stalls`) — a collision corrupts data, never timing. -/
theorem codec_collision (st : ChipState) (ui uio : BitVec 8) (h : runMode ui) (i j : Fin 4)
    (hji : j < i) (hi : issuesCodec (localOf st i) = true) (hj : issuesCodec (localOf st j) = true)
    (hlow : ∀ l : Fin 4, l < j → issuesCodec (localOf st l) = false) :
    (stepChip st true ui uio).codec =
      (stepCodec true st.codec (codecReq st j).2.1 (codecReq st j).2.2.1 (codecReq st j).2.2.2).1 ∧
    (laneEnv i st ui uio).cresp =
      (stepCodec true st.codec (codecReq st j).2.1 (codecReq st j).2.2.1 (codecReq st j).2.2.2).2 := by
  have _ := hji; have _ := hi
  rw [stepChip_codec st ui uio h, laneEnv_cresp, sharedCodec_winner st j hj hlow]
  exact ⟨rfl, rfl⟩

/-- `CODEC` always retires in exactly one cycle: `pc` advances by one and no delay is loaded,
    whatever the codec response (in particular whether or not this lane won arbitration). -/
theorem codec_never_stalls (v : LaneLocal) (e : LaneEnv) (h : issuesCodec v = true) :
    (stepLocal v e).lane.pc = v.lane.pc + 1#6 ∧ (stepLocal v e).lane.delay = 0#8 := by
  simp only [issuesCodec, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hen, hd⟩, hop⟩ := h
  simp only [stepLocal, stepLane, hen, hd, hop, bne_self_eq_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ExactTiming.ite_pc, ExactTiming.ite_delay, setReg,
    Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN,
    Op.JMP, Op.DJNZ, Op.WAITR, Op.EVTOUT, Op.WAITEVT, Op.CODEC]
  simp

/-! ## Exact timing of every straight-line block, on the chip -/

theorem runF_succ' (rom : BitVec 6 → BitVec 16) (inp : Nat → LaneIn) (s : LaneState) (n : Nat) :
    runF rom inp s (n + 1) = stepIn rom (runF rom inp s n) (inp n) := by
  induction n generalizing inp s with
  | zero => rfl
  | succ n ih => rw [runF_succ, ih, runF_succ]

/-- What lane `v` reads on cycle `k` of a local run, as a `runF` input. -/
def localIn (v : LaneLocal) (env : Nat → LaneEnv) (k : Nat) : LaneIn :=
  { inPin := (env k).inPin, evtIn := (env k).evtIn
    hostRx := rxFifoHead (runLocal v env k).fifo, hostRxVld := rxFifoValid (runLocal v env k).fifo
    cresp := (env k).cresp }

/-- An enabled lane's local run is the single-lane runner `runF` on its program. -/
theorem runLocal_lane (v : LaneLocal) (env : Nat → LaneEnv) (hen : v.en = true) (n : Nat) :
    (runLocal v env n).lane = runF (readIMem v.imem) (localIn v env) v.lane n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runF_succ', ← ih]
    obtain ⟨him, hen'⟩ := runLocal_imem v env n
    show stepLane _ _ _ _ _ _ _ _ = _
    rw [him, hen', hen]; rfl

open ExactTiming in
/-- **Exact timing of every straight-line block, chip model, any lane.** While the chip stays in
    run mode, if lane `i` is enabled, sits at `pc = p` with no pending delay, and its instruction
    memory holds straight-line instructions `I 0 .. I (k-1)` at `p .. p+k-1`, then — whatever the
    other lanes run, whatever the pins, events, host and codec do — instruction `j` issues at
    exactly cycle `issueTime I j = Σ_{l<j} (1 + d_l)` (`pc = p + j`, `delay = 0`), and during the
    `d_j` cycles after it the lane is stalled, counting down. -/
theorem chip_block_exact_timing (i : Fin 4) (ins : Nat → BitVec 8 × BitVec 8)
    (hrun : ∀ k, runMode (ins k).1) (st : ChipState) (hen : enOf st i = true)
    (I : Nat → BitVec 16) (k : Nat) (p : BitVec 6)
    (hblk : ∀ j, j < k → readIMem (imemOf st i) (p + BitVec.ofNat 6 j) = I j)
    (hsl : ∀ j, j < k → StraightLine (I j))
    (hpc : (laneOf st i).pc = p) (hd : (laneOf st i).delay = 0#8) :
    (∀ j, j ≤ k →
      (laneOf (chipRun ins st (issueTime I j)) i).pc = p + BitVec.ofNat 6 j ∧
      (laneOf (chipRun ins st (issueTime I j)) i).delay = 0#8) ∧
    (∀ j, j < k → ∀ m, 1 ≤ m → m ≤ (inlineDelay (I j)).toNat + 1 →
      (laneOf (chipRun ins st (issueTime I j + m)) i).pc = p + BitVec.ofNat 6 (j + 1) ∧
      (laneOf (chipRun ins st (issueTime I j + m)) i).delay.toNat = (inlineDelay (I j)).toNat + 1 - m) := by
  have hl : ∀ n, laneOf (chipRun ins st n) i =
      runF (readIMem (imemOf st i)) (localIn (localOf st i) (envAt i ins st)) (laneOf st i) n := by
    intro n
    have := congrArg LaneLocal.lane (lane_trajectory i ins hrun st n)
    exact this.trans (runLocal_lane _ _ hen n)
  simp only [hl]
  exact block_exact_timing _ I k p hblk hsl _ _ hpc hd

/-! ## From lane state to physical output pins -/

/-- The 16 physical output pins `{uio_out, uo_out}` in run mode. -/
def pinsOut (st : ChipState) : BitVec 16 := (chipOutputs st false).uioOut ++ (chipOutputs st false).uoOut

/-- Output-crossbar entry of physical pin `p`: the logical source (`4·lane + pin`) driving it. -/
def selEntry (sel : BitVec 64) (p : Nat) : BitVec 4 := BitVec.extractLsb' (4 * p) 4 sel

theorem route16_bit (src : BitVec 16) (sel : BitVec 64) (p : Nat) (hp : p < 16) :
    BitVec.extractLsb' p 1 (route16 src sel) = mux16 src (selEntry sel p) := by
  unfold route16 selEntry
  have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨
    p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Nat.reduceMul] <;>
  generalize mux16 src (BitVec.extractLsb' 0 4 sel) = b0 <;>
  generalize mux16 src (BitVec.extractLsb' 4 4 sel) = b1 <;>
  generalize mux16 src (BitVec.extractLsb' 8 4 sel) = b2 <;>
  generalize mux16 src (BitVec.extractLsb' 12 4 sel) = b3 <;>
  generalize mux16 src (BitVec.extractLsb' 16 4 sel) = b4 <;>
  generalize mux16 src (BitVec.extractLsb' 20 4 sel) = b5 <;>
  generalize mux16 src (BitVec.extractLsb' 24 4 sel) = b6 <;>
  generalize mux16 src (BitVec.extractLsb' 28 4 sel) = b7 <;>
  generalize mux16 src (BitVec.extractLsb' 32 4 sel) = b8 <;>
  generalize mux16 src (BitVec.extractLsb' 36 4 sel) = b9 <;>
  generalize mux16 src (BitVec.extractLsb' 40 4 sel) = b10 <;>
  generalize mux16 src (BitVec.extractLsb' 44 4 sel) = b11 <;>
  generalize mux16 src (BitVec.extractLsb' 48 4 sel) = b12 <;>
  generalize mux16 src (BitVec.extractLsb' 52 4 sel) = b13 <;>
  generalize mux16 src (BitVec.extractLsb' 56 4 sel) = b14 <;>
  generalize mux16 src (BitVec.extractLsb' 60 4 sel) = b15 <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have : j = 0 := by omega
    subst this
    simp only [BitVec.getLsbD_extractLsb']
    (repeat rw [BitVec.getLsbD_append])
    simp

theorem mux16_bit (x : BitVec 16) (e : BitVec 4) :
    mux16 x e = BitVec.extractLsb' (e.toNat % 4) 1 (BitVec.extractLsb' (4 * (e.toNat / 4)) 4 x) := by
  unfold mux16
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have : j = 0 := by omega
  subst this
  simp [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
  have h1 : e.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  have h2 : 4 * (e.toNat / 4) + e.toNat % 4 = e.toNat := by omega
  simp [h1, h2]

/-- A crossbar output reading logical source `e` only sees nibble `e / 4` of the source bus. -/
theorem mux16_nib (a b : BitVec 16) (e : BitVec 4)
    (h : BitVec.extractLsb' (4 * (e.toNat / 4)) 4 a = BitVec.extractLsb' (4 * (e.toNat / 4)) 4 b) :
    mux16 a e = mux16 b e := by
  rw [mux16_bit, mux16_bit, h]

theorem split16 (x : BitVec 16) : BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 0 8 x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp; omega
  · rw [show 8 + (j - 8) = j by omega]; simp; omega
theorem hi_bit (x : BitVec 16) (p : Nat) (h1 : 8 ≤ p) (h2 : p < 16) :
    BitVec.extractLsb' (p - 8) 1 (BitVec.extractLsb' 8 8 x) = BitVec.extractLsb' p 1 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb']
  have : j = 0 := by omega
  subst this
  rw [show 8 + (p - 8 + 0) = p + 0 by omega]; simp; omega
theorem nib4 (a b c d : BitVec 4) :
    BitVec.extractLsb' 0 4 (d ++ c ++ b ++ a) = a ∧ BitVec.extractLsb' 4 4 (d ++ c ++ b ++ a) = b ∧
    BitVec.extractLsb' 8 4 (d ++ c ++ b ++ a) = c ∧ BitVec.extractLsb' 12 4 (d ++ c ++ b ++ a) = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_extractLsb'] <;>
      (repeat rw [BitVec.getLsbD_append]) <;> simp

theorem selEntry_identity (p : Nat) (hp : p < 16) : (selEntry identitySel64 p).toNat = p := by
  have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨
    p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem bit_split (x : BitVec 16) (p : Nat) :
    BitVec.extractLsb' (p % 4) 1 (BitVec.extractLsb' (4 * (p / 4)) 4 x) = BitVec.extractLsb' p 1 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : j = 0 := by omega
  subst this
  simp only [BitVec.getLsbD_extractLsb']
  have h1 : p % 4 < 4 := by omega
  have h2 : 4 * (p / 4) + p % 4 = p := by omega
  simp only [Nat.add_zero]
  rw [h2]
  simp [h1]

/-- Bit `p` of the fast crossbar (`stepChip`'s `route16Fast`) is the source bit its entry selects.
    (Proved without `route16_identity`, so without `bv_decide`.) -/
theorem route16Fast_bit (src : BitVec 16) (sel : BitVec 64) (p : Nat) (hp : p < 16) :
    BitVec.extractLsb' p 1 (route16Fast src sel) = mux16 src (selEntry sel p) := by
  unfold route16Fast
  split
  · next heq =>
    have : sel = identitySel64 := by simpa using heq
    subst this
    rw [mux16_bit, selEntry_identity p hp, bit_split src p]
  · exact route16_bit src sel p hp

/-- The 16 logical outputs `{lane3.outPin, .., lane0.outPin}` and output enables. -/
def allOut (st : ChipState) : BitVec 16 := st.lane3.outPin ++ st.lane2.outPin ++ st.lane1.outPin ++ st.lane0.outPin
def allOe (st : ChipState) : BitVec 16 := st.lane3.outOe ++ st.lane2.outOe ++ st.lane1.outOe ++ st.lane0.outOe

theorem allOut_nib (st : ChipState) (i : Fin 4) :
    BitVec.extractLsb' (4 * i.val) 4 (allOut st) = (laneOf st i).outPin ∧
    BitVec.extractLsb' (4 * i.val) 4 (allOe st) = (laneOf st i).outOe := by
  revert i
  apply fin4_cases
  · exact ⟨(nib4 _ _ _ _).1, (nib4 _ _ _ _).1⟩
  · exact ⟨(nib4 _ _ _ _).2.1, (nib4 _ _ _ _).2.1⟩
  · exact ⟨(nib4 _ _ _ _).2.2.1, (nib4 _ _ _ _).2.2.1⟩
  · exact ⟨(nib4 _ _ _ _).2.2.2, (nib4 _ _ _ _).2.2.2⟩

theorem pins_route (st : ChipState) :
    pinsOut st = route16Fast (allOut st) st.outSel64 ∧
    (chipOutputs st false).uioOe = BitVec.extractLsb' 8 8 (route16Fast (allOe st) st.outSel64) := by
  simp only [pinsOut, chipOutputs, Bool.false_eq_true, ↓reduceIte]
  exact ⟨split16 _, rfl⟩

/-- **Physical pins driven from lane `i`.** In run mode, if physical output pin `p` (bit `p` of
    `{uio_out, uo_out}`) is routed by the output crossbar from one of lane `i`'s four logical
    outputs, then its value — and for `p ≥ 8` its output enable `uio_oe[p-8]` — is a function of
    lane `i`'s `outPin`/`outOe` alone: two chip states with the same output crossbar and the same
    lane `i` drive the pin identically, whatever the other lanes hold. -/
theorem pin_from_lane (stA stB : ChipState) (i : Fin 4) (p : Nat) (hp : p < 16)
    (hsel : stA.outSel64 = stB.outSel64) (hsrc : (selEntry stA.outSel64 p).toNat / 4 = i.val)
    (hl : laneOf stA i = laneOf stB i) :
    BitVec.extractLsb' p 1 (pinsOut stA) = BitVec.extractLsb' p 1 (pinsOut stB) ∧
    (8 ≤ p → BitVec.extractLsb' (p - 8) 1 (chipOutputs stA false).uioOe =
      BitVec.extractLsb' (p - 8) 1 (chipOutputs stB false).uioOe) := by
  obtain ⟨hoA, heA⟩ := pins_route stA
  obtain ⟨hoB, heB⟩ := pins_route stB
  obtain ⟨nA, mA⟩ := allOut_nib stA i
  obtain ⟨nB, mB⟩ := allOut_nib stB i
  refine ⟨?_, fun h8 => ?_⟩
  · rw [hoA, hoB, route16Fast_bit _ _ p hp, route16Fast_bit _ _ p hp, ← hsel]
    apply mux16_nib
    rw [hsrc, nA, nB, hl]
  · rw [heA, heB, hi_bit _ p h8 hp, hi_bit _ p h8 hp, route16Fast_bit _ _ p hp, route16Fast_bit _ _ p hp, ← hsel]
    apply mux16_nib
    rw [hsrc, mA, mB, hl]

end Plumb.Proofs.LaneIsolation

