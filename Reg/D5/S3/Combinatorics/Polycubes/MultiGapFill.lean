import D5.S3.Combinatorics.Polycubes.MultiGapFill
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Readout of the signed demand in the class-count threshold equivalence. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.MultiGapFill

open _root_.D5.S3.Combinatorics.Polycubes.MultiGapFill
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => z) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℤ) ≠ 1
  decide

private abbrev thresholdArena : Arena where
  signature := signature
  Law T := ∀ {n : ℕ} (m g : Fin n → ℕ) (H : ℤ) (p : Fin n → ℕ),
    requiredCapacity m g H ≤ ∑ j, g j * p j ↔
      T.readout () () H ≤ classWeights (m := m) (fun j => (g j : ℤ)) p

private theorem threshold_zero_rejected : ¬ thresholdArena.Law zero := by
  intro law
  have h := law (n := 0) Fin.elim0 Fin.elim0 2 Fin.elim0
  change requiredCapacity _ _ 2 ≤ _ ↔ (0 : ℤ) ≤ _ at h
  norm_num [requiredCapacity, classWeights] at h

def thresholdFamily : Registration thresholdArena (type_of% @count_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@count_threshold, zero, threshold_zero_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ threshold_zero_rejected
  dependence := depends

def thresholdRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@count_threshold) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.MultiGapFill.count_threshold "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.MultiGapFill.thresholdFamily
  arena := .source ⟨thresholdArena⟩
  objectArena := .source ⟨thresholdArena⟩
  realization := .source thresholdArena ⟨thresholdFamily⟩
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.MultiGapFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  realizationSource := none
  generated := false
  catalog := Lean.Name.anonymous
  localNames := false
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Combinatorics.Polycubes.MultiGapFill
