import D5.S3.ObserverMemory.Algorithms.ArchiveClock.UniformRadius
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the returned radius and of the computed estimate in the statements on the estimate
for one archive. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ObserverMemory.Algorithms.ArchiveClock.UniformRadius

open _root_.D5.S3.ObserverMemory.Algorithms.ArchiveClock.UniformRadius
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Computability

noncomputable section

universe u v w

/-! A clock with one state and no legal action. -/

private abbrev One : Type u := ULift.{u} Unit

private abbrev idleStep : One.{u} → One.{v} → Option (PProd One.{u} One.{w}) := fun _ _ => none
private abbrev idleCost : One.{u} → One.{v} → Int := fun _ _ => 0
private abbrev allSame : One.{w} → One.{w} → Bool := fun _ _ => true
private abbrev single : List One.{u} := [⟨()⟩]

private theorem idle_possible {total : Int}
    (h : archivePossibleCost idleStep.{u, v, w} idleCost allSame single [] total) : total = 0 := by
  obtain ⟨_, _, _, h⟩ := h
  exact (Option.some.inj h).symm

private theorem idle_fits :
    archiveEstimateFits idleStep.{u, v, w} idleCost allSame single [] 0 0 := by
  intro total h
  rw [idle_possible h]
  exact ⟨Int.le_refl 0, Int.le_refl 0⟩

namespace Estimate

private abbrev sig : Signature :=
  signature Unit (fun _ => PProd Int Nat) (fun _ => Nat)

private def actual : Realization sig :=
  realize sig (fun _ _ answer => answer.snd) (fun e => nomatch e)

/-- Every returned radius is replaced by `1`. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State)
    (archive : List (PProd Action Reading)) (answer : PProd Int Nat)
    (_ : approximateArchiveClock step cost sameReading starts archive = some answer),
    archiveEstimateFits step cost sameReading starts archive answer.fst answer.snd ∧
      ∀ (estimate : Int) (radius : Nat),
        archiveEstimateFits step cost sameReading starts archive estimate radius →
          Nat.le (R.readout () () answer) radius

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  cases e : approximateArchiveClock idleStep.{u, v, w} idleCost allSame single [] with
  | none => exact approximateArchiveClock_none _ _ _ _ _ e 0 ⟨0, ⟨()⟩, rfl, rfl⟩
  | some answer => exact Nat.not_succ_le_zero 0 ((h _ _ _ _ _ answer e).2 0 0 idle_fits)

def source : Registration arena.{u, v, w} (type_of% @archive_estimate_optimal.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@archive_estimate_optimal.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v, w}.Law actual rejected rejected_law
  dependence := fun _ => ⟨(), ⟨0, 0⟩, ⟨0, 1⟩, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@archive_estimate_optimal.{u, v, w}) (Realization sig) Unit Unit where
  unitName := .str ``archive_estimate_optimal "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ answer => answer.snd) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Algorithms.ArchiveClock.UniformRadius
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Estimate

namespace Undefined

private abbrev Params : Type (max (u + 1) (v + 1) (w + 1)) :=
  Σ State : Type u, Σ Action : Type v, Σ Reading : Type w,
    Σ _ : State → Action → Option (PProd State Reading), Σ _ : State → Action → Int,
    Σ _ : Reading → Reading → Bool, List State

private abbrev sig : Signature :=
  signature Params.{u, v, w} (fun p => List (PProd p.2.1 p.2.2.1)) (fun _ => Option (PProd Int Nat))

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ p archive => approximateArchiveClock p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
    p.2.2.2.2.2.2 archive) (fun e => nomatch e)

/-- No archive receives an estimate. -/
private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law R := ∀ {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State)
    (archive : List (PProd Action Reading))
    (_ : (R.readout () ⟨State, Action, Reading, step, cost, sameReading, starts⟩ archive :
      Option (PProd Int Nat)) = none),
    ∀ total, ¬ archivePossibleCost step cost sameReading starts archive total

private theorem idle_possible_zero :
    archivePossibleCost idleStep.{u, v, w} idleCost allSame single [] 0 := ⟨0, ⟨()⟩, rfl, rfl⟩

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  exact h idleStep.{u, v, w} idleCost allSame single [] rfl 0 idle_possible_zero

/-! A clock with one state and one action of cost `1` gives different estimates to the empty archive
and to the archive of one step. -/

private abbrev loopStep : One.{u} → One.{v} → Option (PProd One.{u} One.{w}) :=
  fun _ _ => some ⟨⟨()⟩, ⟨()⟩⟩
private abbrev loopCost : One.{u} → One.{v} → Int := fun _ _ => 1

private theorem loop_fits (archive : List (PProd One.{v} One.{w})) (value : Int)
    (replay : replayArchiveClock loopStep.{u, v, w} loopCost allSame archive ⟨()⟩ = some value) :
    archiveEstimateFits loopStep.{u, v, w} loopCost allSame single archive value 0 := by
  rintro total ⟨_, _, _, h⟩
  have e : total = value := Option.some.inj (h.symm.trans replay)
  rw [e]
  exact ⟨Int.le_of_eq (Int.add_zero value).symm, Int.le_of_eq (Int.add_zero value).symm⟩

private theorem loop_estimate (archive : List (PProd One.{v} One.{w})) (value : Int)
    (replay : replayArchiveClock loopStep.{u, v, w} loopCost allSame archive ⟨()⟩ = some value) :
    ∃ answer, approximateArchiveClock loopStep.{u, v, w} loopCost allSame single archive =
      some answer ∧ answer.fst = value := by
  cases e : approximateArchiveClock loopStep.{u, v, w} loopCost allSame single archive with
  | none => exact absurd ⟨0, ⟨()⟩, rfl, replay⟩ (no_estimate_excludes_replays _ _ _ _ _ e value)
  | some answer =>
    refine ⟨answer, rfl, ?_⟩
    have best := archive_estimate_optimal _ _ _ _ _ answer e
    have zero : answer.snd = 0 := Nat.eq_zero_of_le_zero
      (best.2 value 0 (loop_fits archive value replay))
    have near := best.1 value ⟨0, ⟨()⟩, rfl, replay⟩
    rw [zero] at near
    have a : value ≤ answer.fst + 0 := near.1
    have b : answer.fst ≤ value + 0 := near.2
    omega

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  refine ⟨⟨One, One, One, loopStep, loopCost, allSame, single⟩, [], [⟨⟨()⟩, ⟨()⟩⟩], fun h => ?_⟩
  obtain ⟨a, ha, a0⟩ := loop_estimate.{u, v, w} [] 0 rfl
  obtain ⟨b, hb, b1⟩ := loop_estimate.{u, v, w} [⟨⟨()⟩, ⟨()⟩⟩] 1 rfl
  have same : a = b := Option.some.inj (ha.symm.trans (Eq.trans h hb))
  exact absurd (a0.symm.trans ((congrArg PProd.fst same).trans b1)) (by decide)

def source : Registration arena.{u, v, w} (type_of% @no_estimate_excludes_replays.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@no_estimate_excludes_replays.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v, w}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_estimate_excludes_replays.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName := .str ``no_estimate_excludes_replays "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v, w}
    (fun _ p archive => approximateArchiveClock p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2 archive) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Algorithms.ArchiveClock.UniformRadius
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn",
        "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Undefined

end

end Reg.D5.S3.ObserverMemory.Algorithms.ArchiveClock.UniformRadius
