import D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitOverlap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The Poisson-weighted overlap depends on the weight as a function of position. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitOverlap

open _root_.D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit (deficit)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitOverlap (poisson_deficit_overlap)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory ProbabilityTheory Set
open scoped NNReal

private abbrev overlapSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature NNReal (fun _ => ℝ) (fun _ => ℝ)

private def overlapActual : Realization overlapSignature :=
  realize overlapSignature (fun _ a t => cauchyPDFReal 0 a t) (fun e => nomatch e)

private def overlapRejected : Realization overlapSignature :=
  realize overlapSignature (fun _ _ t => (1 + t ^ 2) ^ 2) (fun e => nomatch e)

private def overlapArena : Arena where
  signature := overlapSignature
  Law R := ∀ {a h : ℝ≥0}, 0 < a → 0 < h →
    ∀ (γ η : ℝ) (m n : ℕ) {r s : ℝ}, r ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
      Integrable (fun t : ℝ =>
        deficit m r ((t - γ) / h) * deficit n s ((t - η) / h) * R.readout () a t) ∧
      (∫ t : ℝ, deficit m r ((t - γ) / h) * deficit n s ((t - η) / h) *
          R.readout () a t) ≤
        2 * (m : ℝ) * (n : ℝ) * r * s * (h : ℝ) ^ 3 /
          ((a : ℝ) * ((γ - η) ^ 2 + 4 * (h : ℝ) ^ 2))

private theorem overlap_rejected_law : ¬ overlapArena.Law overlapRejected := by
  intro h
  have hpos : 0 < (1 : ℝ≥0) := zero_lt_one
  have hdepth : (1 : ℝ) ∈ Icc 0 1 := by simp
  have hint := (h hpos hpos 0 0 1 1 hdepth hdepth).1
  change Integrable (fun t : ℝ =>
    deficit 1 1 ((t - 0) / (1 : ℝ≥0)) * deficit 1 1 ((t - 0) / (1 : ℝ≥0)) *
      (1 + t ^ 2) ^ 2) at hint
  have hf : (fun t : ℝ =>
    deficit 1 1 ((t - 0) / (1 : ℝ≥0)) * deficit 1 1 ((t - 0) / (1 : ℝ≥0)) *
      (1 + t ^ 2) ^ 2) = fun _ => 1 := by
    funext t
    have hd : 0 < 1 + t ^ 2 := by positivity
    simp only [deficit, sub_zero, NNReal.coe_one, div_one, pow_one, sub_sub_cancel]
    field_simp [hd.ne']
  rw [hf] at hint
  have hfinite : IsFiniteMeasure (volume : Measure ℝ) := by
    simpa [integrable_const_iff] using hint
  exact not_isFiniteMeasure_iff.mpr Real.volume_univ hfinite

private theorem overlap_dependence : ObservationalDependence overlapSignature overlapActual := by
  intro role
  cases role
  refine ⟨1, 0, 1, ?_⟩
  change cauchyPDFReal 0 1 0 ≠ cauchyPDFReal 0 1 1
  norm_num [cauchyPDFReal_def, Real.pi_ne_zero]

def overlapFamily : Registration overlapArena (type_of% @poisson_deficit_overlap) where
  actual := overlapActual
  bridge := Iff.rfl
  variation := ⟨@poisson_deficit_overlap, overlapRejected, overlap_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    overlapArena.Law overlapActual overlapRejected overlap_rejected_law
  dependence := overlap_dependence

def overlapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@poisson_deficit_overlap) (Realization overlapSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitOverlap.poisson_deficit_overlap.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitOverlap.overlapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨overlapArena⟩
  objectArena := .source ⟨overlapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source overlapArena ⟨overlapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize overlapSignature (fun _ a t => cauchyPDFReal 0 a t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitOverlap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitOverlap
