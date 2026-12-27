import D5.S3.ObserverMemory.Algorithms.ArchiveClock.ExactRecovery
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the list of starts in the statements on exact recovery of archive
clocks. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ObserverMemory.Algorithms.ArchiveClock.ExactRecovery

open _root_.D5.S3.ObserverMemory.Algorithms.ArchiveClock.ExactRecovery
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

private theorem same_sound (a b : One.{w}) : same a b = true ↔ a = b :=
  ⟨fun _ => Subsingleton.elim a b, fun _ => rfl⟩

private theorem not_exact :
    ¬ HasExactArchiveDecoder step.{u, v, w} cost same both := by
  rintro ⟨d, h⟩
  have zero := h [⟨⟨()⟩, ⟨()⟩⟩] 0 ⟨0, ⟨false⟩, rfl, rfl⟩
  have one := h [⟨⟨()⟩, ⟨()⟩⟩] 1 ⟨1, ⟨true⟩, rfl, rfl⟩
  exact absurd (zero.symm.trans one) (by decide)

namespace EqualCosts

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
    (sameReading : Reading → Reading → Bool) (starts : List State),
    HasExactArchiveDecoder step cost sameReading starts ↔
      ForArchiveStartPairs (R.readout () State starts) (fun x y => ∀ archive left right,
        replayArchiveClock step cost sameReading archive x = some left →
        replayArchiveClock step cost sameReading archive y = some right → left = right)

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := fun h =>
  not_exact ((h step.{u, v, w} cost same both).mpr (fun _ _ _ _ hx => nomatch hx))

private theorem dependence : ObservationalDependence sig.{u} actual :=
  fun _ => ⟨Two, [], both, fun h => nomatch h⟩

def source : Registration arena.{u, v, w} (type_of% @exact_recovery_iff_equal_costs.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_recovery_iff_equal_costs.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v, w}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_recovery_iff_equal_costs.{u, v, w}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``exact_recovery_iff_equal_costs "audit"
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
    owner := `D5.S3.ObserverMemory.Algorithms.ArchiveClock.ExactRecovery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EqualCosts

namespace ReachableSteps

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
    (sameReading : Reading → Reading → Bool) (_ : ∀ a b, sameReading a b = true ↔ a = b)
    (starts : List State),
    HasExactArchiveDecoder step cost sameReading starts ↔
      ReachableEdgesHaveEqualCost step cost (R.readout () State starts)

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := fun h =>
  not_exact ((h step.{u, v, w} cost same same_sound both).mpr
    (fun _ _ ⟨_, _, _, _, hx, _⟩ => nomatch hx))

private theorem dependence : ObservationalDependence sig.{u} actual :=
  fun _ => ⟨Two, [], both, fun h => nomatch h⟩

def source :
    Registration arena.{u, v, w} (type_of% @exact_recovery_iff_reachable_steps.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_recovery_iff_reachable_steps.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v, w}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_recovery_iff_reachable_steps.{u, v, w}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``exact_recovery_iff_reachable_steps "audit"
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
    owner := `D5.S3.ObserverMemory.Algorithms.ArchiveClock.ExactRecovery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReachableSteps

end

end Reg.D5.S3.ObserverMemory.Algorithms.ArchiveClock.ExactRecovery
