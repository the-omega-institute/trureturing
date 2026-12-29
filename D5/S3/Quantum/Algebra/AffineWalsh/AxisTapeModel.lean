/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Private heads preserve axis locality over time while shared addressing can transmit data. -/

import Init.Data.List.Nat.Find
import D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding
import D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition

namespace D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel

open FiniteAffine AxisTermLocality
open D5.S0.Computability.WordNetwork (Tape Word Direction Fault biTagReference encodeDirection)

set_option autoImplicit false

/-- A physical port consumes only the corresponding output axis of its word term. -/
inductive Port where
  | next | write | left | right | stop | decision | fault

abbrev Controller := Port → WordTerm Bool

/-- Every root uses only input wires, fixed literals, composition and halfword exchange.
Sharing a fixed term between roots is allowed. -/
def Legal (p : Controller) : Prop :=
  ∀ port, XorFromComposition.withoutXor (p port)

/-- Each axis owns its own two-digit register, tape split and terminal latch.
In the four-symbol interface, the list entries of the owned tape satisfy Tape.Valid. -/
structure Lane where
  control : Fin 4 × Fin 4
  tape : Tape
  terminal : Option (Fault ⊕ Bool)

abbrev State := Fin 3 → Lane

private def assemble (f : Fin 3 → Fin 4 × Fin 4) : Affine :=
  ⟨((f 0).1, (f 1).1, (f 2).1), ((f 0).2, (f 1).2, (f 2).2)⟩

private theorem assemble_axis (f : Fin 3 → Fin 4 × Fin 4) (i : Fin 3) :
    axisPair i (assemble f) = f i := by
  fin_cases i <;> rfl

private def scanDigit (t : Tape) : Fin 4 :=
  ⟨t.scan.val % 4, Nat.mod_lt _ (by decide)⟩

/-- The two formal input wires carry the register and the current cell, respectively. -/
def assignment (s : State) : Bool → Affine
  | false => assemble (fun i => (s i).control)
  | true => assemble (fun i => (0, scanDigit (s i).tape))

private theorem assignment_axis_congr {a b : State} {i : Fin 3} (same : a i = b i) :
    ∀ slot, axisPair i (assignment a slot) = axisPair i (assignment b slot) := by
  intro slot
  cases slot <;> simp only [assignment, assemble_axis, same]

private def commit (lane : Lane) (ports : Port → Fin 4 × Fin 4) : Lane :=
  if lane.terminal.isSome then lane
  else
    let digit := fun port => (ports port).2
    if digit .fault ≠ 0 then
      { lane with terminal := some (.inl (if digit .fault = 1 then .state else .symbol)) }
    else if digit .stop = 1 then
      { lane with terminal := some (.inr (decide (digit .decision = 1))) }
    else
      let dir : Direction :=
        if digit .left = 1 then .left else if digit .right = 1 then .right else .stay
      { lane with control := ports .next, tape := lane.tape.update (digit .write) dir }

/-- One public clock edge samples and commits every lane. A terminal latch freezes its own lane. -/
def step (p : Controller) (s : State) : State := fun i =>
  commit (s i) (fun port => axisPair i ((p port).eval (assignment s)))

def run (p : Controller) : Nat → State → State
  | 0, s => s
  | n + 1, s => step p (run p n s)

private theorem step_axis_congr (p : Controller) {a b : State} {i : Fin 3}
    (same : a i = b i) : step p a i = step p b i := by
  have ports :
      (fun port => axisPair i ((p port).eval (assignment a))) =
        (fun port => axisPair i ((p port).eval (assignment b))) :=
    funext fun port => (p port).eval_axis_congr i _ _ (assignment_axis_congr same)
  unfold step
  rw [same, ports]

/-- The entire owned register, tape and terminal latch agree at every fixed elapsed tick count.
The conclusion holds even in the larger term language with packed XOR. -/
theorem run_axis_congr (p : Controller) (fuel : Nat) (a b : State) (i : Fin 3)
    (same : a i = b i) : run p fuel a i = run p fuel b i := by
  induction fuel with
  | zero => exact same
  | succ n ih => exact step_axis_congr p ih

/-- Install a register word with no data-dependent change to any tape or terminal latch. -/
def loadRegister (base : State) (w : Word) : State :=
  fun i => { base i with control := axisPair i (affineCode.symm w) }

/-- Neither I3 conversion can be implemented by any fixed number of private-head ticks
with the stated register input and output layout. -/
theorem run_codec_requires_crossing (p : Controller) (fuel : Nat) (base : State) :
    (¬ ∀ (n : Fin 16) (i : Fin 3),
      (run p fuel (loadRegister base (AxisRecoding.raw n)) i).control =
        axisPair i (affineCode.symm (AxisRecoding.encode n))) ∧
    (¬ ∀ (n : Fin 16) (i : Fin 3),
      (run p fuel (loadRegister base (AxisRecoding.encode n)) i).control =
        axisPair i (affineCode.symm (AxisRecoding.raw n))) := by
  constructor
  · intro codec
    have same := congrArg Lane.control (run_axis_congr p fuel
      (loadRegister base (AxisRecoding.raw 0)) (loadRegister base (AxisRecoding.raw 4)) 0 rfl)
    rw [codec 0 0, codec 4 0] at same
    exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.fst same)
  · intro codec
    have same := congrArg Lane.control (run_axis_congr p fuel
      (loadRegister base (AxisRecoding.encode 0)) (loadRegister base (AxisRecoding.encode 4)) 1 rfl)
    rw [codec 0 1, codec 4 1] at same
    exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.snd same)

/-- In the shared-head extension, a second track follows the reference driver's movement
on blank. Its own write is fixed at zero and its output is the following scan. -/
def sharedScan (q : Fin 6) (track : Tape) : Option Word :=
  match biTagReference.code q .blank with
  | .halt _ => none
  | .step _ dir _ => some ((track.update 0 (encodeDirection dir)).scan)

/-- The reference driver's states zero and one choose opposite directions on blank.
The observing track distinguishes them from the same initial tape and head. -/
theorem shared_head_breaks_locality :
    ∃ track : Tape, sharedScan 0 track ≠ sharedScan 1 track :=
  ⟨⟨[1], []⟩, by decide⟩

/-- Whether axis zero carries the true decision at the specified tick. -/
private def driverTrueAt (p : Controller) (s : State) (tick : Nat) : Bool :=
  match (run p tick s 0).terminal with
  | some (.inr true) => true
  | _ => false

/-- Search positive ticks through the given horizon for the first true latch on axis zero. -/
def firstDriverTrue (p : Controller) (horizon : Nat) (s : State) : Option Nat :=
  (List.range' 1 horizon).find? (driverTrueAt p s)

/-- An external observer samples axis one at the tick selected by axis zero. -/
def sampleAtDriverTrue (p : Controller) (horizon : Nat) (s : State) : Option Word :=
  (firstDriverTrue p horizon s).map (fun tick => (run p tick s 1).tape.scan)

private theorem firstDriverTrue_eq_some (p : Controller) (horizon : Nat) (s : State)
    (tick : Nat) :
    firstDriverTrue p horizon s = some tick ↔
      0 < tick ∧ tick ≤ horizon ∧ driverTrueAt p s tick = true ∧
        ∀ j, 0 < j → j < tick → driverTrueAt p s j = false := by
  unfold firstDriverTrue
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hit, i, hi, hvalue, earlier⟩
    simp only [List.getElem_range', Nat.one_mul] at hvalue
    have hi' : i < horizon := by simpa using hi
    refine ⟨by omega, by omega, hit, ?_⟩
    intro j hj hjtick
    have hji : j - 1 < i := by omega
    have hjrange : j - 1 < (List.range' 1 horizon).length := by
      simpa using (Nat.lt_trans hji hi')
    have hget : (List.range' 1 horizon)[j - 1]'hjrange = j := by
      simp only [List.getElem_range', Nat.one_mul]
      omega
    have hmiss := earlier (j - 1) hji
    rw [hget] at hmiss
    cases htest : driverTrueAt p s j <;> simp [htest] at hmiss ⊢
  · rintro ⟨hpos, hle, hit, earlier⟩
    have hi : tick - 1 < (List.range' 1 horizon).length := by
      simpa only [List.length_range'] using (show tick - 1 < horizon by omega)
    refine ⟨hit, tick - 1, hi, ?_, ?_⟩
    · simp only [List.getElem_range', Nat.one_mul]
      omega
    · intro j hj
      simp only [List.getElem_range', Nat.one_mul]
      have hmiss := earlier (1 + j) (by omega) (by omega)
      simp [hmiss]

private def stopClockController : Controller
  | .stop | .write => .variable false
  | .next => .constant (FiniteAffine.constant (1, 2, 0))
  | .decision => .constant (FiniteAffine.constant (1, 1, 1))
  | .left | .right | .fault => .constant (FiniteAffine.constant (0, 0, 0))

private def stopClockInput (digit : Fin 4) : State := fun i =>
  ⟨(0, if i = 0 then digit else 0), ⟨[], []⟩, none⟩

/-- Another lane's first true latch can select distinguishable tape observations,
even though every common positive or zero tick preserves the observed lane. -/
theorem other_axis_stop_breaks_sampling_locality :
    ∃ p : Controller, Legal p ∧ ∃ a b : State,
      a 1 = b 1 ∧
      (∀ i, (a i).terminal = none ∧ (b i).terminal = none) ∧
      (∀ i, (a i).tape.Valid ∧ (b i).tape.Valid) ∧
      firstDriverTrue p 2 a = some 1 ∧ firstDriverTrue p 2 b = some 2 ∧
      (∀ tick, run p tick a 1 = run p tick b 1) ∧
      sampleAtDriverTrue p 2 a ≠ sampleAtDriverTrue p 2 b := by
  have same : stopClockInput 1 1 = stopClockInput 0 1 := rfl
  have early : firstDriverTrue stopClockController 2 (stopClockInput 1) = some 1 := by
    apply (firstDriverTrue_eq_some _ _ _ _).2
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro j positive before
    omega
  have late : firstDriverTrue stopClockController 2 (stopClockInput 0) = some 2 := by
    apply (firstDriverTrue_eq_some _ _ _ _).2
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro j positive before
    have : j = 1 := by omega
    subst j
    decide
  refine ⟨stopClockController, ?_, stopClockInput 1, stopClockInput 0, same,
    ?_, ?_, early, late, ?_, ?_⟩
  · intro port
    cases port <;> exact True.intro
  · intro i
    exact ⟨rfl, rfl⟩
  · intro i
    simp [stopClockInput, Tape.Valid]
  · intro tick
    exact run_axis_congr stopClockController tick _ _ 1 same
  · simp only [sampleAtDriverTrue, early, late, Option.map_some]
    change (some (0 : Word)) ≠ some 2
    decide

end D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel
