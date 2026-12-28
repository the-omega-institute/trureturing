import D5.S3.FiniteGroups.HeapDiscrepancy.OddWeightDigits
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands

/-! Observation of the number of agreements in the reading with the weights `2^i`.

The statement `agreement_iff` is not registered here. Its bound variables occur only as arguments of
a predicate, so the only reading is the truth value of the predicate. -/

compile_only_with_mathlib

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OddWeightDigits

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.OddWeightDigits
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.WeightedDigits (LiftWord SwitchAgrees switchTest switchScore)

noncomputable section

private def empty : LiftWord := (fun _ => false, false)

/-- One triple of empty words is counted once. -/
private theorem empty_score :
    switchScore 0 (fun _ => 0) 0 (fun _ => false) [(empty, empty, empty)] = 1 :=
  congrArg List.length (List.filter_cons_of_pos (l := [])
    (((score_eq 0 (fun _ => 0) 0 fun _ => false).1 empty empty empty).mpr ⟨0, rfl⟩))

private abbrev sigScore : Signature :=
  signature (Σ _ : Nat, (Nat → Bool) → Bool)
    (fun _ => List (LiftWord × LiftWord × LiftWord)) (fun _ => Nat)

private def actualScore : Realization sigScore :=
  realize sigScore (fun _ p sample => switchScore p.1 (fun _ => Omega.Int.zero) Omega.Int.zero p.2
      sample) (fun e => nomatch e)

/-- Every count is replaced by zero. -/
private def rejectedScore : Realization sigScore :=
  realize sigScore (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependenceScore : ObservationalDependence sigScore actualScore := by
  intro _
  exact ⟨⟨0, fun _ => false⟩, [], [(empty, empty, empty)], fun h =>
    nomatch (h.trans empty_score : 0 = 1)⟩

namespace ScoreEq

private abbrev arena : Arena where
  signature := sigScore
  Law observed := ∀ (m : Omega.Nat) (a : Omega.Nat → Omega.Int) (c : Omega.Int)
      (f : (Omega.Nat → Omega.Bool) → Omega.Bool),
      Omega.And
        (∀ x y z : LiftWord,
          Omega.Iff (Omega.Eq (switchTest m a c f (Omega.Prod.mk x (Omega.Prod.mk y z)))
            Omega.Bool.true) (SwitchAgrees m a c f x y z))
        (∀ sample : Omega.List (Omega.Prod LiftWord (Omega.Prod LiftWord LiftWord)),
          Omega.Eq (switchScore m a c f sample)
            (observed.readout () ⟨m, f⟩ sample))

private theorem rejected_law : ¬ arena.Law rejectedScore := fun h =>
  absurd (empty_score.symm.trans ((h 0 (fun _ => 0) 0 fun _ => false).2 [(empty, empty, empty)]))
    (by decide)

def source : Registration arena (type_of% @score_eq) where
  actual := actualScore
  bridge := Iff.rfl
  variation := ⟨@score_eq, rejectedScore, rejected_law⟩
  sensitivity := sensitivity arena.Law actualScore rejectedScore rejected_law
  dependence := dependenceScore

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@score_eq) (Realization sigScore) Unit Unit where
  unitName := .str ``score_eq "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigScore (fun _ p sample => switchScore p.1 (fun _ => Omega.Int.zero)
      Omega.Int.zero p.2 sample) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.OddWeightDigits
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ScoreEq

end

end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OddWeightDigits
