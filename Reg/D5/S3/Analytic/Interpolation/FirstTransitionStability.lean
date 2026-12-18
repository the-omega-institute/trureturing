import D5.S3.Analytic.Interpolation.FirstTransitionStability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit for the first-transition stability bound. -/

open MeasureTheory Real Set LeanInformationAudit
open D5.S3.Analytic.Interpolation.FirstTransitionStability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.Interpolation.FirstTransitionStability

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _a : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p ε => (p.2 - p.1) * ε + p.2 * √(2 * (p.2 - p.1) * ε / p.1))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∀ {a b ε : ℝ}, 0 < a → a ≤ b → 0 ≤ ε →
    ∀ (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ t ∈ Icc a b, |survival μ t - survival ν t| ≤ ε) →
      (∫ t in Icc a b, |tail μ t - tail ν t|) ≤ V.readout () ⟨a, b⟩ ε

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let x : Icc (1 : ℝ) 1 := ⟨1, le_rfl, le_rfl⟩
  let μ := Measure.dirac x
  have hbound := h (a := 1) (b := 1) (ε := 0) zero_lt_one le_rfl le_rfl μ μ
    (fun t _ => by simp)
  change (∫ t in Icc (1 : ℝ) 1, |tail μ t - tail μ t|) ≤ -1 at hbound
  norm_num at hbound

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨1, 2⟩, 1, 0, ?_⟩
  change (2 - 1 : ℝ) * 1 + 2 * √(2 * (2 - 1) * 1 / 1) ≠
    (2 - 1 : ℝ) * 0 + 2 * √(2 * (2 - 1) * 0 / 1)
  norm_num
  positivity

def family : Registration arena (type_of% @tail_area_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tail_area_le, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@tail_area_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Interpolation.FirstTransitionStability.tail_area_le.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.FirstTransitionStability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p ε => (p.2 - p.1) * ε + p.2 * √(2 * (p.2 - p.1) * ε / p.1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Interpolation.FirstTransitionStability
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev properTimeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _p : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def properTimeActual : Realization properTimeSignature :=
  realize properTimeSignature (fun _ p ε => p.2 * ε ^ ((p.1-1/2) / (p.1+1))) (fun e => nomatch e)

private def properTimeRejected : Realization properTimeSignature :=
  realize properTimeSignature (fun _ _ _ => -1) (fun e => nomatch e)

def properTimeArena : Arena where
  signature := properTimeSignature
  Law V := ∀ {a b β M p : ℝ}, 0 < a → a < b → 0 ≤ β → 0 ≤ M → 1/2 < p → p < 2 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      ∀ (Q₁ Q₂ : Measure (Icc a b)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂],
      (∀ t ∈ Icc a b, |survival Q₁ t - survival Q₂ t| ≤ ε) →
      (∀ᵐ w ∂Q₁, a < w.1) → (∀ᵐ w ∂Q₂, a < w.1) →
      Integrable (fun w => (w.1-a)^(-p)) Q₁ → Integrable (fun w => (w.1-a)^(-p)) Q₂ →
      (∫ w, (w.1-a)^(-p) ∂Q₁) ≤ M → (∫ w, (w.1-a)^(-p) ∂Q₂) ≤ M →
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
  have hbound := hC 1 zero_lt_one le_rfl μ μ (fun _ _ => by simp)
    hpos hpos hi hi hM hM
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
  unitName := `D5.S3.Analytic.Interpolation.FirstTransitionStability.proper_time_tail_distance_le.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.FirstTransitionStability.properTimeFamily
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
    owner := `D5.S3.Analytic.Interpolation.FirstTransitionStability
    definition := none
    coordinates := #[4, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "arg", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Analytic.Interpolation.FirstTransitionStability
