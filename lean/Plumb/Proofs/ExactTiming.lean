import Plumb.Spec.ISA
import Plumb.Firmware.Run

/-!
# Exact timing of every straight-line block (`Plumb.Proofs.ExactTiming`)

`docs/ISA.md` §2: *any straight-line sequence of non-waiting instructions `I_0 .. I_{k-1}` with
inline delays `d_0 .. d_{k-1}` executes in exactly `Σ (1 + d_j)` clock cycles.*

Proved here for every program, on one enabled lane, against arbitrary inputs (pins, event bus,
host FIFO, codec response — `runF` quantifies over all of them). The block is a hypothesis about
the instruction memory contents.

* A **straight-line** instruction (`StraightLine`) is any instruction except those that stall or
  branch: `WAITPIN`, `WAITEVT` mode 0 (wait), `JMP`, `DJNZ`, and `WAITR` (whose delay is a
  register value, not an inline constant). `WAITEVT` modes 1-3, `CODEC`, `HOST_IO`, `EVTOUT`,
  ALU, … are all straight-line.
* Its **inline delay** (`inlineDelay`) is `imm8` for `NOP`/`DELAY`, `imm[7:2]` for `OUTBIT` and
  `INBIT`, and `0` for everything else.
* `issueTime I j = Σ_{l<j} (1 + d_l)`.

`block_exact_timing`: instruction `I_j` (for `j = k`, whatever follows the block) is fetched at
exactly cycle `issueTime I j`, and on each of the `d_j` cycles after it the lane is stalled,
counting down. `block_duration`: the block ends — `pc = p + k`, `delay = 0` — at exactly
`Σ_{j<k} (1 + d_j)`. The chip and RTL versions are `LaneIsolation.chip_block_exact_timing` and
`RtlLane.rtl_block_exact_timing`.
-/

namespace Plumb.Proofs.ExactTiming

open Plumb.Spec Plumb.Firmware

/-- Opcode field `inst[15:12]`. -/
def opOf (inst : BitVec 16) : BitVec 4 := BitVec.extractLsb' 12 4 inst

/-- Non-waiting, non-branching instruction: not `WAITPIN`, not `WAITEVT` mode 0, not `JMP`, not
    `DJNZ`, not `WAITR`. -/
def StraightLine (inst : BitVec 16) : Prop :=
  opOf inst ≠ Op.WAITPIN ∧ opOf inst ≠ Op.JMP ∧ opOf inst ≠ Op.DJNZ ∧ opOf inst ≠ Op.WAITR ∧
  ¬ (opOf inst = Op.WAITEVT ∧ BitVec.extractLsb' 10 2 inst = 0#2)

/-- The inline delay of an instruction: `imm8` for `NOP`, `imm[7:2]` for `OUTBIT`/`INBIT`, else 0. -/
def inlineDelay (inst : BitVec 16) : BitVec 8 :=
  if opOf inst = Op.NOP then BitVec.extractLsb' 0 8 inst
  else if opOf inst = Op.OUTBIT ∨ opOf inst = Op.INBIT then
    0#2 ++ BitVec.extractLsb' 2 6 (BitVec.extractLsb' 0 8 inst)
  else 0#8

/-- Cycle at which instruction `j` of the block issues: `Σ_{l<j} (1 + d_l)`. -/
def issueTime (I : Nat → BitVec 16) : Nat → Nat
  | 0 => 0
  | j + 1 => issueTime I j + 1 + (inlineDelay (I j)).toNat

theorem issueTime_eq_sum (I : Nat → BitVec 16) (k : Nat) :
    issueTime I k = ((List.range k).map (fun j => 1 + (inlineDelay (I j)).toNat)).sum := by
  induction k with
  | zero => rfl
  | succ k ih => rw [issueTime, ih, List.range_succ]; simp; omega

theorem ite_pc {c : Prop} [Decidable c] (a b : LaneState) :
    (if c then a else b).pc = if c then a.pc else b.pc := by split <;> rfl
theorem ite_delay {c : Prop} [Decidable c] (a b : LaneState) :
    (if c then a else b).delay = if c then a.delay else b.delay := by split <;> rfl

/-- **One straight-line instruction.** An enabled lane with no pending delay executing a
    straight-line instruction advances `pc` by one and loads `delay` with the inline delay,
    whatever its inputs. -/
theorem step_straight (s : LaneState) (inst : BitVec 16) (inPin evtIn : BitVec 4)
    (hostRx : BitVec 8) (hostRxVld : BitVec 1) (cresp : CodecResp)
    (hd : s.delay = 0#8) (hsl : StraightLine inst) :
    (stepLane true s inst inPin evtIn hostRx hostRxVld cresp).pc = s.pc + 1#6 ∧
    (stepLane true s inst inPin evtIn hostRx hostRxVld cresp).delay = inlineDelay inst := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hsl
  unfold opOf at h1 h2 h3 h4 h5
  unfold inlineDelay opOf
  generalize hop : BitVec.extractLsb' 12 4 inst = op at *
  simp only [stepLane, hd, hop, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ite_pc, ite_delay, setReg]
  have hall : ∀ x : BitVec 4, x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨
      x = 7#4 ∨ x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨
      x = 15#4 := by decide
  have hrd : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by decide
  rcases hall op with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Op.NOP, Op.LDI, Op.ALU, Op.ADDI, Op.SETPIN, Op.SETOE, Op.OUTBIT, Op.INBIT, Op.WAITPIN,
      Op.JMP, Op.DJNZ, Op.WAITR, Op.EVTOUT, Op.WAITEVT, Op.CODEC] at h1 h2 h3 h4 h5 ⊢
  intro h; exact absurd h h5


/-- A stalled lane (`delay ≠ 0`) holds `pc` and counts `delay` down by one, whatever its inputs. -/
theorem step_stall (s : LaneState) (inst : BitVec 16) (inPin evtIn : BitVec 4)
    (hostRx : BitVec 8) (hostRxVld : BitVec 1) (cresp : CodecResp) (hd : s.delay ≠ 0#8) :
    (stepLane true s inst inPin evtIn hostRx hostRxVld cresp).pc = s.pc ∧
    (stepLane true s inst inPin evtIn hostRx hostRxVld cresp).delay = s.delay - 1#8 := by
  have : (s.delay != 0#8) = true := by simpa using hd
  simp [stepLane, this]

/-- Countdown: for `m ≤ delay`, `m` cycles later `pc` is unchanged and `delay` dropped by `m`. -/
theorem run_countdown (rom : BitVec 6 → BitVec 16) (m : Nat) :
    ∀ (inp : Nat → LaneIn) (s : LaneState), m ≤ s.delay.toNat →
    (runF rom inp s m).pc = s.pc ∧ (runF rom inp s m).delay.toNat = s.delay.toNat - m := by
  induction m with
  | zero => intro inp s _; exact ⟨rfl, by simp [runF_zero]⟩
  | succ m ih =>
    intro inp s hm
    have hd : s.delay ≠ 0#8 := by
      intro h; rw [h] at hm; simp at hm
    obtain ⟨hpc, hdl⟩ := step_stall s (rom s.pc) (inp 0).inPin (inp 0).evtIn (inp 0).hostRx
      (inp 0).hostRxVld (inp 0).cresp hd
    have hdn : (stepIn rom s (inp 0)).delay.toNat = s.delay.toNat - 1 := by
      unfold stepIn; rw [hdl, BitVec.toNat_sub_of_le]
      · simp
      · rw [BitVec.le_def]; have : s.delay.toNat ≠ 0 := fun h => hd (BitVec.eq_of_toNat_eq h)
        simp; omega
    rw [runF_succ]
    obtain ⟨a, b⟩ := ih (fun k => inp (k + 1)) (stepIn rom s (inp 0)) (by rw [hdn]; omega)
    refine ⟨a.trans hpc, ?_⟩
    rw [b, hdn]; omega

theorem pc_add_succ (p : BitVec 6) (j : Nat) :
    p + BitVec.ofNat 6 j + 1#6 = p + BitVec.ofNat 6 (j + 1) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp

/-- Instruction `j` of the block issued at `issueTime I j` (lane at `p + j`, no pending delay):
    one cycle later `pc = p + j + 1` and `delay = d_j`; it then stalls exactly `d_j` cycles. -/
theorem after_issue (rom : BitVec 6 → BitVec 16) (inp : Nat → LaneIn) (s : LaneState)
    (inst : BitVec 16) (hrom : rom s.pc = inst) (hsl : StraightLine inst) (hd : s.delay = 0#8)
    (m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ (inlineDelay inst).toNat + 1) :
    (runF rom inp s m).pc = s.pc + 1#6 ∧
    (runF rom inp s m).delay.toNat = (inlineDelay inst).toNat + 1 - m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [runF_succ]
  have hs := step_straight s inst (inp 0).inPin (inp 0).evtIn (inp 0).hostRx (inp 0).hostRxVld
    (inp 0).cresp hd hsl
  have hst : stepIn rom s (inp 0) = stepLane true s inst (inp 0).inPin (inp 0).evtIn (inp 0).hostRx
      (inp 0).hostRxVld (inp 0).cresp := by unfold stepIn; rw [hrom]
  obtain ⟨a, b⟩ := run_countdown rom m (fun k => inp (k + 1)) (stepIn rom s (inp 0))
    (by rw [hst, hs.2]; omega)
  rw [hst] at a b ⊢
  rw [a, hs.1, b, hs.2]
  exact ⟨rfl, by omega⟩

/-- **Exact timing of every straight-line block (lane level).** Let instruction memory hold the
    straight-line instructions `I 0 .. I (k-1)` at `p, p+1, .., p+k-1` (addresses mod 64), and let an
    enabled lane sit at `pc = p` with no pending delay. Then, against *any* inputs:

    1. for every `j ≤ k`, at cycle `issueTime I j = Σ_{l<j} (1 + d_l)` the lane is at `pc = p + j`
       with `delay = 0` — instruction `j` issues on exactly that cycle;
    2. for every `j < k` and every `1 ≤ m ≤ d_j + 1`, at cycle `issueTime I j + m` the lane is at
       `pc = p + j + 1` with `delay = d_j + 1 - m`, so for `m ≤ d_j` it is stalled (`delay ≠ 0`)
       and issues nothing.

    Hence the block takes exactly `Σ_{j<k} (1 + d_j)` cycles. -/
theorem block_exact_timing (rom : BitVec 6 → BitVec 16) (I : Nat → BitVec 16) (k : Nat)
    (p : BitVec 6) (hblk : ∀ j, j < k → rom (p + BitVec.ofNat 6 j) = I j)
    (hsl : ∀ j, j < k → StraightLine (I j))
    (inp : Nat → LaneIn) (s : LaneState) (hpc : s.pc = p) (hd : s.delay = 0#8) :
    (∀ j, j ≤ k →
      (runF rom inp s (issueTime I j)).pc = p + BitVec.ofNat 6 j ∧
      (runF rom inp s (issueTime I j)).delay = 0#8) ∧
    (∀ j, j < k → ∀ m, 1 ≤ m → m ≤ (inlineDelay (I j)).toNat + 1 →
      (runF rom inp s (issueTime I j + m)).pc = p + BitVec.ofNat 6 (j + 1) ∧
      (runF rom inp s (issueTime I j + m)).delay.toNat = (inlineDelay (I j)).toNat + 1 - m) := by
  have stall : ∀ j, j < k → (runF rom inp s (issueTime I j)).pc = p + BitVec.ofNat 6 j →
      (runF rom inp s (issueTime I j)).delay = 0#8 →
      ∀ m, 1 ≤ m → m ≤ (inlineDelay (I j)).toNat + 1 →
      (runF rom inp s (issueTime I j + m)).pc = p + BitVec.ofNat 6 (j + 1) ∧
      (runF rom inp s (issueTime I j + m)).delay.toNat = (inlineDelay (I j)).toNat + 1 - m := by
    intro j hj hp hz m h1 h2
    rw [runF_add]
    have := after_issue rom (fun t => inp (t + issueTime I j)) _ (I j)
      (by rw [hp]; exact hblk j hj) (hsl j hj) hz m h1 h2
    rw [this.1, hp, pc_add_succ]
    exact ⟨rfl, this.2⟩
  have issue : ∀ j, j ≤ k →
      (runF rom inp s (issueTime I j)).pc = p + BitVec.ofNat 6 j ∧
      (runF rom inp s (issueTime I j)).delay = 0#8 := by
    intro j
    induction j with
    | zero => intro _; simp [issueTime, runF_zero, hpc, hd]
    | succ j ih =>
      intro hj
      obtain ⟨hp, hz⟩ := ih (by omega)
      have := stall j (by omega) hp hz ((inlineDelay (I j)).toNat + 1) (by omega) (Nat.le_refl _)
      have he : issueTime I (j + 1) = issueTime I j + ((inlineDelay (I j)).toNat + 1) := by
        simp [issueTime]; omega
      rw [he]
      refine ⟨this.1, ?_⟩
      apply BitVec.eq_of_toNat_eq; rw [this.2]; simp
  exact ⟨issue, fun j hj => stall j hj (issue j (by omega)).1 (issue j (by omega)).2⟩

/-- **The block's duration.** Corollary of `block_exact_timing`: after exactly
    `Σ_{j<k} (1 + d_j)` cycles the block has finished (`pc = p + k`, no pending delay), and at every
    earlier cycle that is not some `issueTime I j` the lane is stalled. -/
theorem block_duration (rom : BitVec 6 → BitVec 16) (I : Nat → BitVec 16) (k : Nat)
    (p : BitVec 6) (hblk : ∀ j, j < k → rom (p + BitVec.ofNat 6 j) = I j)
    (hsl : ∀ j, j < k → StraightLine (I j))
    (inp : Nat → LaneIn) (s : LaneState) (hpc : s.pc = p) (hd : s.delay = 0#8) :
    let T := ((List.range k).map (fun j => 1 + (inlineDelay (I j)).toNat)).sum
    (runF rom inp s T).pc = p + BitVec.ofNat 6 k ∧ (runF rom inp s T).delay = 0#8 := by
  intro T
  rw [show T = issueTime I k from (issueTime_eq_sum I k).symm]
  exact (block_exact_timing rom I k p hblk hsl inp s hpc hd).1 k (Nat.le_refl _)

end Plumb.Proofs.ExactTiming
