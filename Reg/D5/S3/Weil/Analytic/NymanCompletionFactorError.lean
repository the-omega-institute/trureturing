import D5.S3.Weil.Analytic.NymanCompletionFactorError
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Analytic.NymanCompletionFactorError

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Analytic.NymanCompletionFactorError
open LeanInformationAudit MeasureTheory

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ ε => ε) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∃ K : ℝ, 0 < K ∧ ∀ ε k : ℝ,
    0 ≤ ε → ε ≤ 1 / 8 → 0 ≤ k → k ≤ 1 →
      MemLp (correction ε k) 2 mellinMeasure ∧
      Real.sqrt (∫ t, ‖correction ε k t‖ ^ 2 ∂mellinMeasure) ≤ K * R.readout () () ε

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨K, hK, h⟩
  have hbad := (h 0 0 le_rfl (by norm_num) le_rfl (by norm_num)).2
  change Real.sqrt (∫ t, ‖correction 0 0 t‖ ^ 2 ∂mellinMeasure) ≤ K * (-1) at hbad
  linarith [Real.sqrt_nonneg (∫ t, ‖correction 0 0 t‖ ^ 2 ∂mellinMeasure)]

private theorem dependence : ObservationalDependence signature actual := by
  intro p
  refine ⟨p, 0, 1 / 8, ?_⟩
  change (0 : ℝ) ≠ 1 / 8
  norm_num

def family : Registration arena (type_of% @uniform_completion_factor_mellin_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨uniform_completion_factor_mellin_error, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_completion_factor_mellin_error) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Analytic.NymanCompletionFactorError.uniform_completion_factor_mellin_error.audit
  realizationName := `Reg.D5.S3.Weil.Analytic.NymanCompletionFactorError.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ε => ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Analytic.NymanCompletionFactorError
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Analytic.NymanCompletionFactorError

