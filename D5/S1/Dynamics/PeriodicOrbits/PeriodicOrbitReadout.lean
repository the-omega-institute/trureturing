/- GID: D5/S1/Dynamics/PeriodicOrbits/PeriodicOrbitReadout
   generality: G
   mirror-B: D5/B/S1/Dynamics/PeriodicOrbits/PeriodicOrbitReadout
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The multiset of observations over a full return period is phase-invariant and its stutter-reduced trace has zero ticks. -/

import Mathlib.Data.List.Destutter
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.Function.Iterate

namespace D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout

open Function

variable {State Observation : Type*}

/-- Ordered observations of the first `width` states, starting at the given state. -/
def orbitTrace (advance : State → State) (observe : State → Observation) (width : Nat)
    (start : State) : List Observation :=
  (List.range width).map fun i => observe ((advance^[i]) start)

private theorem orbitTrace_cons (advance : State → State) (observe : State → Observation)
    (width : Nat) (start : State) : orbitTrace advance observe (width + 1) start =
      observe start :: orbitTrace advance observe width (advance start) := by
  simp [orbitTrace, List.range_succ_eq_map, List.map_map, Function.comp_def, iterate_succ_apply]

/-- One period of observations with multiplicity and without the time ordering. -/
def ensemble (advance : State → State) (observe : State → Observation) (period : Nat)
    (start : State) : Multiset Observation :=
  orbitTrace advance observe period start

private theorem ensemble_step (advance : State → State) (observe : State → Observation)
    (period : Nat) (start : State) (returns : (advance^[period]) start = start) :
    ensemble advance observe period (advance start) = ensemble advance observe period start := by
  cases period with
  | zero => rfl
  | succ n =>
    have final : (advance^[n]) (advance start) = start := (iterate_succ_apply _ _ _).symm.trans returns
    have step : orbitTrace advance observe (n + 1) (advance start) =
        orbitTrace advance observe n (advance start) ++ [observe start] := by
      simp [orbitTrace, List.range_succ, final]
    unfold ensemble
    rw [step, orbitTrace_cons]
    exact Quot.sound (List.perm_append_singleton _ _)

/-- Ensemble observations of an entire period remain equal at each phase of the orbit. -/
theorem ensemble_at_iterate (advance : State → State) (observe : State → Observation)
    (period : Nat) (start : State) (returns : (advance^[period]) start = start) (phase : Nat) :
    ensemble advance observe period ((advance^[phase]) start) = ensemble advance observe period start := by
  induction phase with
  | zero => rfl
  | succ phase ih =>
    rw [iterate_succ_apply']
    have shiftedReturn : (advance^[period]) ((advance^[phase]) start) = (advance^[phase]) start := by
      exact ((Commute.refl advance).iterate_iterate period phase start).trans
        (congrArg (advance^[phase]) returns)
    exact (ensemble_step advance observe period _ shiftedReturn).trans ih

/-- A full-period ensemble readout produces a constant trace, including the empty trace. -/
theorem ensemble_trace_constant (advance : State → State) (observe : State → Observation)
    (period : Nat) (start : State) (returns : (advance^[period]) start = start) (width : Nat) :
    orbitTrace advance (ensemble advance observe period) width start =
      List.replicate width (ensemble advance observe period start) := by
  simp only [orbitTrace, ensemble_at_iterate advance observe period start returns]
  change List.map (Function.const Nat _) (List.range width) = _
  rw [List.map_const, List.length_range]
  rfl

private theorem destutter_replicate_nonempty [DecidableEq Observation] (a : Observation)
    (width : Nat) : (List.replicate (width + 1) a).destutter (· ≠ ·) = [a] := by
  induction width with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.destutter_cons_cons]
    simp only [ne_self_iff_false, ite_false]
    rwa [← List.destutter_cons', ← List.replicate_succ]

/-- When the total ensemble is read at each phase, the stutter-reduced trace has no
change after the first observation. This includes the empty observation window. -/
theorem ensemble_tick_count_zero [DecidableEq Observation]
    (advance : State → State) (observe : State → Observation) (period : Nat) (start : State)
    (returns : (advance^[period]) start = start) (width : Nat) :
    ((orbitTrace advance (ensemble advance observe period) width start).destutter (· ≠ ·)).length - 1 = 0 := by
  rw [ensemble_trace_constant _ _ _ _ returns]
  cases width with
  | zero => rfl
  | succ n => rw [destutter_replicate_nonempty]; rfl


end D5.S1.Dynamics.PeriodicOrbits.PeriodicOrbitReadout
