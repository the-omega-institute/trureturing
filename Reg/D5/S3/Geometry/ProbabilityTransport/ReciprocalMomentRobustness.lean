import D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentRobustness
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The essential oscillation comparison uses the budget of the conserving errors. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentRobustness

open _root_.CostTransport.ReciprocalMomentRobustness
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter
open scoped Classical

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := BudgetSignature
  Law O := ∀
      (Q : Measure ℝ) [IsFiniteMeasure Q] (g : ℝ → ℝ) (_hg : Integrable g Q)
      {c l q r ρ : ℝ} (_hc : 0 < c) (_hcl : c ≤ l) (_hQ : ∀ᵐ w ∂Q, c ≤ w)
      (_hq : q ∈ Icc l r) (_hρ : 0 ≤ ρ),
      (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, e w / w ∂Q) = 0 →
        (∫ w, |e w / w| ∂Q) ≤ ρ → IsMinOn (correction Q (g + e)) (Icc l r) q) ↔
      ∀ t ∈ Icc l r,
        let F (w : ℝ) := max (w - q) 0 - max (w - t) 0
        (O.readout () () ρ / 2) * (if Q = 0 then 0 else essSup F Q - essInf F Q) ≤
          correction Q g t - correction Q g q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let Q : Measure ℝ := Measure.dirac 1 + Measure.dirac 3
  let e (w : ℝ) := 2*w - 3
  have hQ : ∀ᵐ w ∂Q, (1 : ℝ) ≤ w := by
    norm_num [Q, ae_add_measure_iff, ae_dirac_eq]
  have hq : (1 : ℝ) ∈ Icc 1 2 := by norm_num
  have ht : (2 : ℝ) ∈ Icc 1 2 := by norm_num
  have integrate (f : ℝ → ℝ) : (∫ w, f w ∂Q) = f 1 + f 3 := by
    change (∫ w, f w ∂(Measure.dirac 1 + Measure.dirac 3)) = _
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp [integral_dirac]
  have he : Integrable e Q :=
    integrable_add_measure.mpr ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩
  have hz : (∫ w, e w / w ∂Q) = 0 := by rw [integrate]; norm_num [e]
  have hb : (∫ w, |e w / w| ∂Q) ≤ 2 := by rw [integrate]; norm_num [e]
  have budgetLaw := law Q (0 : ℝ → ℝ) (by simp) (c := 1) (l := 1) (q := 1) (r := 2)
    (ρ := 2) zero_lt_one le_rfl hQ hq (by norm_num)
  have hReadout : rejected.readout () () (2 : ℝ) = 0 := rfl
  have hCompare : ∀ t ∈ Icc (1 : ℝ) 2,
      let F (w : ℝ) := max (w - 1) 0 - max (w - t) 0
      (rejected.readout () () 2 / 2) * (if Q = 0 then 0 else essSup F Q - essInf F Q) ≤
        correction Q (0 : ℝ → ℝ) t - correction Q (0 : ℝ → ℝ) 1 := by
    intro t _
    simp [hReadout, correction]
  have bad := budgetLaw.mpr hCompare e he hz hb ht
  change correction Q ((0 : ℝ → ℝ) + e) 1 ≤ correction Q ((0 : ℝ → ℝ) + e) 2 at bad
  simp only [zero_add] at bad
  unfold correction at bad
  rw [integrate, integrate] at bad
  norm_num [e] at bad

def family : Registration arena (type_of% @stable_iff_balanced_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stable_iff_balanced_gap, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_iff_balanced_gap) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.ReciprocalMomentRobustness.stable_iff_balanced_gap.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentRobustness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentRobustness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentRobustness
