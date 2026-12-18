import D5.S3.Analytic.Interpolation.ProperTimeMomentStability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit for the proper-time negative-moment recovery bound. -/

open MeasureTheory Real Set LeanInformationAudit
open D5.S3.Analytic.Interpolation.FirstTransitionStability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

open D5.S3.Analytic.Interpolation.ProperTimeMomentStability

namespace Reg.D5.S3.Analytic.Interpolation.ProperTimeMomentStability

noncomputable section

abbrev properTimeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _p : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def properTimeActual : Realization properTimeSignature :=
  realize properTimeSignature (fun _ p ε => p.2 * ε ^ ((p.1-1/2) / (p.1+1))) (fun e => nomatch e)

private def properTimeRejected : Realization properTimeSignature :=
  realize properTimeSignature (fun _ _ _ => -1) (fun e => nomatch e)

def properTimeArena : Arena where
  signature := properTimeSignature
  Law V := ∀ {a b β M p : ℝ}, 0 < a → a < b → 0 ≤ β → 0 ≤ M → 1/2 < p → p < 2 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 ≤ ε →
      ∀ (Q₁ Q₂ : Measure (Icc a b)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂],
      (∀ t ∈ Icc a b, |survival Q₁ t - survival Q₂ t| ≤ ε) →
      (∀ᵐ w ∂Q₁, a < w.1) → (∀ᵐ w ∂Q₂, a < w.1) →
      Integrable (fun w => (w.1-a)^(-p)) Q₁ → Integrable (fun w => (w.1-a)^(-p)) Q₂ →
      (∫ w, (w.1-a)^(-p) ∂Q₁) ≤ M → (∫ w, (w.1-a)^(-p) ∂Q₂) ≤ M →
      IntegrableOn (properTimeTailDistanceDensity β Q₁ Q₂) (Ioc 0 (b-a)) ∧
        (∫ x in Ioc 0 (b-a), properTimeTailDistanceDensity β Q₁ Q₂ x) ≤
          V.readout () ⟨p, C⟩ ε

private theorem proper_time_rejected_law : ¬ properTimeArena.Law properTimeRejected := by
  intro h
  obtain ⟨C, _, hC⟩ := h (a := 1) (b := 2) (β := 1) (M := 1) (p := 1)
    zero_lt_one (by norm_num) zero_le_one zero_le_one (by norm_num) (by norm_num)
  let x : Icc (1 : ℝ) 2 := ⟨2, by norm_num, le_rfl⟩
  let μ := Measure.dirac x
  have hpos : ∀ᵐ w ∂μ, (1 : ℝ) < w.1 := by
    simp [μ, ae_dirac_eq, x]
  have hi : Integrable (fun w : Icc (1 : ℝ) 2 => (w.1-1)^(-(1:ℝ))) μ :=
    integrable_dirac (by simp)
  have hM : (∫ w, (w.1-1)^(-(1:ℝ)) ∂μ) ≤ 1 := by
    rw [show μ = Measure.dirac x from rfl, integral_dirac]
    norm_num [x]
  have hbound := (hC 1 zero_le_one μ μ (fun _ _ => by simp)
    hpos hpos hi hi hM hM).2
  change (∫ w in Ioc (0 : ℝ) (2-1), properTimeTailDistanceDensity 1 μ μ w) ≤ -1 at hbound
  norm_num [properTimeTailDistanceDensity] at hbound

private theorem proper_time_actual_dependence :
    ObservationalDependence properTimeSignature properTimeActual := by
  intro role
  cases role
  refine ⟨⟨1, 1⟩, 1, 0, ?_⟩
  change (1 : ℝ) * 1 ^ ((1-1/2)/(1+1)) ≠ 1 * 0 ^ ((1-1/2)/(1+1))
  norm_num [Real.zero_rpow]

def properTimeFamily : Registration properTimeArena (type_of% @proper_time_tail_distance_le) where
  actual := properTimeActual
  bridge := Iff.rfl
  variation := ⟨@proper_time_tail_distance_le, properTimeRejected, proper_time_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    properTimeArena.Law properTimeActual properTimeRejected proper_time_rejected_law
  dependence := proper_time_actual_dependence


def properTimeAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@proper_time_tail_distance_le) (Realization properTimeSignature) Unit Unit where
  unitName := `D5.S3.Analytic.Interpolation.ProperTimeMomentStability.proper_time_tail_distance_le.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.ProperTimeMomentStability.properTimeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨properTimeArena⟩
  objectArena := .source ⟨properTimeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source properTimeArena ⟨properTimeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize properTimeSignature
    (fun _ p ε => p.2 * ε ^ ((p.1-1/2) / (p.1+1))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Interpolation.ProperTimeMomentStability
    definition := none
    coordinates := #[4, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Analytic.Interpolation.ProperTimeMomentStability
