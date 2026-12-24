import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyWindowShort
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Analytic.Fourier.CauchyWindowShort

open _root_.D5.S3.Analytic.Fourier.CauchyWindowOperator
open _root_.D5.S3.Analytic.Fourier.CauchyWindowShort
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

noncomputable section

abbrev signature : Signature where
  Params := ℝ
  State A := PhysicalL2 A →L[ℂ] PhysicalL2 A
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ T => ‖T‖) (fun e => nomatch e)

def rejectedLower : Realization signature :=
  realize signature (fun i _ T => if i then ‖T‖ else 0) (fun e => nomatch e)

def rejectedUpper : Realization signature :=
  realize signature (fun i _ T => if i then 2 else ‖T‖) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {A : ℝ} (hA : 0 < A) (_hsmall : A ≤ 1 / 2),
    1 - A ^ 2 / 12 + 19 * A ^ 4 / 720 - (17 / 560) * A ^ 6 ≤ R.readout false A (physicalOperator hA) ∧
      R.readout true A (physicalOperator hA) ≤ 1 - A ^ 2 / 12 + 19 * A ^ 4 / 720 + (35 / 1728) * A ^ 6

private theorem rejected_lower_law : ¬ arena.Law rejectedLower := by
  intro h
  have hb := (h (A := 1 / 2) (by norm_num) (by norm_num)).1
  norm_num [rejectedLower, realize] at hb

private theorem rejected_upper_law : ¬ arena.Law rejectedUpper := by
  intro h
  have hb := (h (A := 1 / 2) (by norm_num) (by norm_num)).2
  norm_num [rejectedUpper, realize] at hb

private theorem actual_sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    cases i
    · refine ⟨rejectedLower, ?_, rfl, rejected_lower_law⟩
      intro j hj
      cases j
      · exact (hj rfl).elim
      · rfl
    · refine ⟨rejectedUpper, ?_, rfl, rejected_upper_law⟩
      intro j hj
      cases j
      · rfl
      · exact (hj rfl).elim
  · intro e
    exact nomatch e

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  have hA : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨1 / 2, 0, physicalOperator hA, ?_⟩
  change ‖(0 : PhysicalL2 (1 / 2) →L[ℂ] PhysicalL2 (1 / 2))‖ ≠ ‖physicalOperator hA‖
  rw [norm_zero]
  have h := (physical_window_operator_short_expansion hA (le_refl _)).1
  norm_num at h
  linarith

def family : Registration arena (type_of% @physical_window_operator_short_expansion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨physical_window_operator_short_expansion, rejectedLower, rejected_lower_law⟩
  sensitivity := actual_sensitivity
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_window_operator_short_expansion) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Fourier.CauchyWindowShort.unit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyWindowShort.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ T => ‖T‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyWindowShort
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }, {
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Fourier.CauchyWindowShort
