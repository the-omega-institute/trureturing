import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Analytic.GoldenTomography.NormalizedSchurResponse

/-! The normalized left-port readout varies even when the two sweeps coincide. -/

set_option autoImplicit false

namespace Reg.D5.S3.Analytic.GoldenTomography.NormalizedSchurResponse

open _root_.D5.S3.Analytic.GoldenTomography.NormalizedSchurResponse
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ _ x => extendedLeft x / (extendedLeft x + extendedRight x)) (fun e => nomatch e)

private noncomputable def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  (∀ x : ℝ, 1 ≤ x →
    let reading := R.readout () () x
    0 < baseLeft x + baseRight x ∧ 0 < extendedLeft x + extendedRight x ∧
    baseLeft x / (baseLeft x + baseRight x) = reading ∧
    baseRight x / (baseLeft x + baseRight x) =
      extendedRight x / (extendedLeft x + extendedRight x)) ∧
  (baseLeft 1 = extendedLeft 1 ∧ baseRight 1 = extendedRight 1) ∧
  (baseLeft 2 + baseRight 2 - (extendedLeft 2 + extendedRight 2) = 2 / 945)

private abbrev arena : Arena := ⟨signature, law⟩

private theorem rejected_law : ¬ law rejected := by
  intro h
  have reading := (h.1 1 le_rfl).2.2.1
  change baseLeft 1 / (baseLeft 1 + baseRight 1) = 0 at reading
  norm_num [baseLeft, baseRight] at reading

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 1, 2, ?_⟩
  change extendedLeft 1 / (extendedLeft 1 + extendedRight 1) ≠
    extendedLeft 2 / (extendedLeft 2 + extendedRight 2)
  norm_num [extendedLeft, extendedRight]

noncomputable def family : Registration arena (type_of% @normalized_schur_reading_obstruction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalized_schur_reading_obstruction, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity law actual rejected rejected_law
  dependence := dependence

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@normalized_schur_reading_obstruction) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.GoldenTomography.NormalizedSchurResponse.normalized_schur_reading_obstruction.__information_unit
  realizationName := `Reg.D5.S3.Analytic.GoldenTomography.NormalizedSchurResponse.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.GoldenTomography.NormalizedSchurResponse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.GoldenTomography.NormalizedSchurResponse
