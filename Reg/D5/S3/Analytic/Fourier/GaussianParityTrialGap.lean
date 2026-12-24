import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.GaussianParityTrialGap
import Reg.Support.SingleDependentReadout

/-! The cosine-product observation in the unit-window comparison. -/

namespace Reg.D5.S3.Analytic.Fourier.GaussianParityTrialGap

open _root_.D5.S3.Analytic.Fourier.GaussianParityTrialGap (abs_trial_gap_sub_quadratic_le)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Fourier.Concentration.FiniteSincCollisionMoment (intervalMean)
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Real

noncomputable section

abbrev meanSignature := signature Unit (fun _ => ℝ → ℝ) (fun _ => ℝ)

private def actual : Realization meanSignature :=
  realize meanSignature (fun _ _ f => intervalMean 1 f) (fun e => nomatch e)

private def rejected : Realization meanSignature :=
  realize meanSignature (fun _ _ f => |intervalMean 1 f| + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := meanSignature
  Law R := ∀ (b u : ℝ) (_ : 0 < b) (_ : sin (2 * b) = 0),
    |2 * (R.readout () () (fun x => cos (b * x) * cos ((b + u) * x)) ^ 2 -
      intervalMean 1 (fun x => sin (b * x) * sin ((b + u) * x)) ^ 2) -
      cos (2 * b) * (u / b - u ^ 2 / (2 * b ^ 2))| ≤
      (2 / (3 * b) + 7 / (2 * b ^ 3)) * |u| ^ 3

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hpi : (0 : ℝ) < π := pi_pos
  have hz : sin (2 * π) = 0 := sin_two_pi
  have hactual := abs_trial_gap_sub_quadratic_le π 0 hpi hz
  have hchanged := law π 0 hpi hz
  simp only [rejected, realize] at hchanged
  simp only [add_zero, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_pow (by decide : (3 : ℕ) ≠ 0), sub_zero, mul_zero, abs_zero,
    abs_nonpos_iff] at hactual hchanged
  let c := intervalMean 1 (fun x => cos (π * x) * cos (π * x))
  let s := intervalMean 1 (fun x => sin (π * x) * sin (π * x))
  change 2 * (c ^ 2 - s ^ 2) = 0 at hactual
  change 2 * ((|c| + 1) ^ 2 - s ^ 2) = 0 at hchanged
  nlinarith [sq_abs c, abs_nonneg c]

private theorem dependence : ObservationalDependence meanSignature actual := by
  intro _
  refine ⟨(), fun _ => 0, fun _ => 1, ?_⟩
  change intervalMean 1 (fun _ => (0 : ℝ)) ≠ intervalMean 1 (fun _ => (1 : ℝ))
  norm_num [intervalMean, intervalIntegral.integral_const]

def meanEvidence : Registration arena (type_of% @abs_trial_gap_sub_quadratic_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨abs_trial_gap_sub_quadratic_le, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def meanRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    abs_trial_gap_sub_quadratic_le (Realization meanSignature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Fourier.GaussianParityTrialGap.meanUnit
  realizationName := `Reg.D5.S3.Analytic.Fourier.GaussianParityTrialGap.meanEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨meanEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanSignature (fun _ _ f => intervalMean 1 f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.GaussianParityTrialGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg",
        "fn", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Fourier.GaussianParityTrialGap
