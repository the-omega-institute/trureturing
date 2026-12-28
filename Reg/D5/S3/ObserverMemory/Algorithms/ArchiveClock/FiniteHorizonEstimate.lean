import D5.S3.ObserverMemory.Algorithms.ArchiveClock.FiniteHorizonEstimate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the list of starts in the statement on the returned estimate of an
archive clock. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ObserverMemory.Algorithms.ArchiveClock.FiniteHorizonEstimate

open _root_.D5.S3.ObserverMemory.Algorithms.ArchiveClock.FiniteHorizonEstimate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Computability

noncomputable section

universe u v w

/-! A clock with two states whose single action keeps the state and costs `1` in one state. -/

private abbrev One : Type u := ULift.{u} Unit
private abbrev Two : Type u := ULift.{u} Bool

private abbrev step : Two.{u} → One.{v} → Option (PProd Two.{u} One.{w}) :=
  fun x _ => some ⟨x, ⟨()⟩⟩
private abbrev cost : Two.{u} → One.{v} → Int := fun x _ => if x.down then 1 else 0
private abbrev same : One.{w} → One.{w} → Bool := fun _ _ => true
private abbrev both : List Two.{u} := [⟨false⟩, ⟨true⟩]

namespace EstimateReturned

private abbrev sig : Signature :=
  signature (Type u) (fun State => List State) (fun State => List State)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ starts => starts) (fun e => nomatch e)

/-- Every list of starts is replaced by the empty one. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State)
    (archive : List (PProd Action Reading)),
    (∃ answer, approximateArchiveClock step cost sameReading (R.readout () State starts) archive =
      some answer) ↔ ∃ total, archivePossibleCost step cost sameReading starts archive total

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  obtain ⟨_, returned⟩ :=
    (h step.{u, v, w} cost same both []).mpr ⟨0, 0, ⟨false⟩, rfl, rfl⟩
  exact nomatch returned

private theorem dependence : ObservationalDependence sig.{u} actual :=
  fun _ => ⟨Two, [], both, fun h => nomatch h⟩

def source :
    Registration arena.{u, v, w} (type_of% @estimate_returned_iff_replay_exists.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@estimate_returned_iff_replay_exists.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v, w}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@estimate_returned_iff_replay_exists.{u, v, w}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``estimate_returned_iff_replay_exists "audit"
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
  readout := some (realize sig.{u} (fun _ _ starts => starts)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Algorithms.ArchiveClock.FiniteHorizonEstimate
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EstimateReturned

end

end Reg.D5.S3.ObserverMemory.Algorithms.ArchiveClock.FiniteHorizonEstimate
