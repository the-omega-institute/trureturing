import D5.S3.Analytic.Interpolation.RelativeBandRecovery
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the exact strict-tail discrepancy on a separating gap. -/

open MeasureTheory Set LeanInformationAudit
open scoped ENNReal
open D5.S3.Analytic.Interpolation.FirstTransitionStability
open D5.S3.Analytic.Interpolation.RelativeBandRecovery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.Interpolation.RelativeBandRecovery

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ {a b l₁ l₂ r₁ r₂ m : ℝ}
    (_ha : 0 < a) (_hLR : l₂ ≤ r₁)
    (_hm : 0 ≤ m) (Q left right : Measure (Icc a b))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure left] [IsProbabilityMeasure right]
    {η : ℝ≥0∞} (_hη : η ≠ ∞)
    (_hL : ENNReal.ofReal m • left ≤ min η 1 • Q)
    (_hR : ENNReal.ofReal m • right ≤ η • Q)
    (_hLSupport : ∀ᵐ x ∂left, x.1 ∈ Icc l₁ l₂)
    (_hRSupport : ∀ᵐ x ∂right, x.1 ∈ Icc r₁ r₂),
    ∃ A : Measure (Icc a b),
      A = Q - ENNReal.ofReal m • left + ENNReal.ofReal m • right ∧
      IsProbabilityMeasure A ∧ (1 - η) • Q ≤ A ∧ A ≤ (1 + η) • Q ∧
      (∀ f : Icc a b → ℝ, Integrable f Q →
        (∫ x, f x ∂A) - (∫ x, f x ∂Q) =
          m * ((∫ x, f x ∂right) - (∫ x, f x ∂left))) ∧
      (∀ t ≥ 0,
        let K := fun w : ℝ => max (1 - t / w) 0
        let lo := max a l₁
        let hi := min b r₂
        m * (K r₁ - K l₂) ≤ survival A t - survival Q t ∧
        survival A t - survival Q t ≤ m * (K hi - K lo) ∧
        survival A t - survival Q t ≤ m * ((hi - lo) / hi)) ∧
      ∀ t ∈ Ico l₂ r₁, V.readout () () (tail A t - tail Q t) m

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let l : Icc (1 : ℝ) 2 := ⟨1, le_rfl, by norm_num⟩
  let r : Icc (1 : ℝ) 2 := ⟨2, by norm_num, le_rfl⟩
  have hl : ∀ᵐ x ∂Measure.dirac l, x.1 ∈ Icc (1 : ℝ) 1 :=
    (ae_dirac_iff (measurable_subtype_coe measurableSet_Icc)).2 ⟨le_rfl, le_rfl⟩
  have hr : ∀ᵐ x ∂Measure.dirac r, x.1 ∈ Icc (2 : ℝ) 2 :=
    (ae_dirac_iff (measurable_subtype_coe measurableSet_Icc)).2 ⟨le_rfl, le_rfl⟩
  obtain ⟨_, _, _, _, _, _, _, hFalse⟩ := h
    (a := 1) (b := 2) (l₁ := 1) (l₂ := 1) (r₁ := 2) (r₂ := 2) (m := 0)
    zero_lt_one (by norm_num) le_rfl
    (Measure.dirac l) (Measure.dirac l) (Measure.dirac r)
    (η := 0) (by simp) (by simp) (by simp) hl hr
  exact hFalse 1 ⟨le_rfl, by norm_num⟩

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact one_ne_zero ((congrFun h 0).mp rfl)

def family : Registration arena (type_of% @exists_relative_recovery_law_of_separated_bands) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_relative_recovery_law_of_separated_bands, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_relative_recovery_law_of_separated_bands) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Interpolation.RelativeBandRecovery.exists_relative_recovery_law_of_separated_bands.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.RelativeBandRecovery.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Interpolation.RelativeBandRecovery
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Interpolation.RelativeBandRecovery
