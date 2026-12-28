/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Private heads preserve axis locality over time while shared addressing can transmit data. -/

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

end D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel
