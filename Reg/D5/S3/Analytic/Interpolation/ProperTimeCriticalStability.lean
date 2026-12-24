import D5.S3.Analytic.Interpolation.ProperTimeCriticalStability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit for the proper-time critical recovery bound. -/

open MeasureTheory Real Set LeanInformationAudit
open D5.S3.Analytic.Interpolation.FirstTransitionStability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

open D5.S3.Analytic.Interpolation.ProperTimeMomentStability
open D5.S3.Analytic.Interpolation.ProperTimeCriticalStability

namespace Reg.D5.S3.Analytic.Interpolation.ProperTimeCriticalStability

noncomputable section

abbrev properTimeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def properTimeActual : Realization properTimeSignature :=
  realize properTimeSignature (fun _ C ε => C * (Real.sqrt ε * (1 + Real.sqrt (Real.log (1 / ε))))) (fun e => nomatch e)

private def properTimeRejected : Realization properTimeSignature :=
  realize properTimeSignature (fun _ _ _ => -1) (fun e => nomatch e)

def properTimeArena : Arena where
  signature := properTimeSignature
  Law V := ∀ {a b β M : ℝ}, 0 < a → a < b → 0 ≤ β → 0 ≤ M →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      ∀ (Q₁ Q₂ : Measure (Icc a b)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂],
      (∀ t ∈ Icc a b, |survival Q₁ t - survival Q₂ t| ≤ ε) →
      (∀ᵐ w ∂Q₁, a < w.1) → (∀ᵐ w ∂Q₂, a < w.1) →
      Integrable (fun w => (w.1-a)^(-2 : ℝ)) Q₁ → Integrable (fun w => (w.1-a)^(-2 : ℝ)) Q₂ →
      (∫ w, (w.1-a)^(-2 : ℝ) ∂Q₁) ≤ M → (∫ w, (w.1-a)^(-2 : ℝ) ∂Q₂) ≤ M →
      IntegrableOn (properTimeTailDistanceDensity β Q₁ Q₂) (Ioc 0 (b-a)) ∧
        (∫ x in Ioc 0 (b-a), properTimeTailDistanceDensity β Q₁ Q₂ x) ≤
          V.readout () C ε

private theorem proper_time_rejected_law : ¬ properTimeArena.Law properTimeRejected := by
  intro h
  obtain ⟨C, _, hC⟩ := h (a := 1) (b := 2) (β := 1) (M := 1)
    zero_lt_one (by norm_num) zero_le_one zero_le_one
  let x : Icc (1 : ℝ) 2 := ⟨2, by norm_num, le_rfl⟩
  let μ := Measure.dirac x
  have hpos : ∀ᵐ w ∂μ, (1 : ℝ) < w.1 := by
    simp [μ, ae_dirac_eq, x]
  have hi : Integrable (fun w : Icc (1 : ℝ) 2 => (w.1-1)^(-2 : ℝ)) μ :=
    integrable_dirac (by simp)
  have hM : (∫ w, (w.1-1)^(-2 : ℝ) ∂μ) ≤ 1 := by
    rw [show μ = Measure.dirac x from rfl, integral_dirac]
    norm_num [x]
  have hbound := (hC 1 zero_lt_one le_rfl μ μ (fun _ _ => by simp)
    hpos hpos hi hi hM hM).2
  change (∫ w in Ioc (0 : ℝ) (2-1), properTimeTailDistanceDensity 1 μ μ w) ≤ -1 at hbound
  norm_num [properTimeTailDistanceDensity] at hbound

private theorem proper_time_actual_dependence :
    ObservationalDependence properTimeSignature properTimeActual := by
  intro role
  cases role
  refine ⟨1, 1, 1 / 16, ?_⟩
  change (1 : ℝ) * (Real.sqrt 1 * (1 + Real.sqrt (Real.log (1 / 1)))) ≠
    1 * (Real.sqrt (1 / 16) * (1 + Real.sqrt (Real.log (1 / (1 / 16)))))
  have hlog : Real.log 16 < 4 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
    norm_num at h ⊢
    linarith
  have hsqrt : Real.sqrt (Real.log 16) < 2 :=
    (Real.sqrt_lt (Real.log_nonneg (by norm_num)) (by norm_num : (0 : ℝ) ≤ 2)).2
      (by linarith only [hlog])
  have hs : Real.sqrt (1 / 16 : ℝ) = 1 / 4 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [hs]
  linarith

def properTimeFamily : Registration properTimeArena (type_of% @proper_time_critical_tail_distance_le) where
  actual := properTimeActual
  bridge := Iff.rfl
  variation := ⟨@proper_time_critical_tail_distance_le, properTimeRejected, proper_time_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    properTimeArena.Law properTimeActual properTimeRejected proper_time_rejected_law
  dependence := proper_time_actual_dependence


def properTimeAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@proper_time_critical_tail_distance_le) (Realization properTimeSignature) Unit Unit where
  unitName := `D5.S3.Analytic.Interpolation.ProperTimeCriticalStability.proper_time_critical_tail_distance_le.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.ProperTimeCriticalStability.properTimeFamily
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
    (fun _ C ε => C * (Real.sqrt ε * (1 + Real.sqrt (Real.log (1 / ε))))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Interpolation.ProperTimeCriticalStability
    definition := none
    coordinates := #[8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Analytic.Interpolation.ProperTimeCriticalStability
