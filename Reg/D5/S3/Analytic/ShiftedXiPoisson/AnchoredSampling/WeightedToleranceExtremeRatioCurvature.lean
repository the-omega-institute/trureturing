import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature

/-! Dependent observations of the attained share curvature in the extreme-ratio regimes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature (weighted_anchor_share_extreme_ratio_saturation_curvature)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover (criticalParameter critical_parameter)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Set
open scoped Topology

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature

open WeightedToleranceJointSaturationCurvature
  (actual attained_selection dependence finite_ratio_audit_sample signature zeroReadout)

private def extremeRatioArena : Arena where
  signature := signature
  Law R :=
    ∀ {γ : ℝ}, 0 < γ →
    let readCost := R.readout () γ
    let cost := fun t η r z => readCost (t, η, r, z)
    ∀ (t η p : ℕ → ℝ),
      (∀ n, t n ∈ Ioc 0 1) → (∀ n, η n ∈ Ioc 0 1) → (∀ n, p n ∈ Ioo 0 1) →
      Tendsto t atTop (𝓝 0) → Tendsto η atTop (𝓝 0) →
      let v := fun n => criticalParameter (t n)
      ∀ (opt : ℕ → ℝ → ℝ × ℝ),
        (∀ n, ∀ r ∈ Ioo 0 1,
          opt n r ∈ legalRatios ∧ IsMinOn (cost (t n) (η n) r) legalRatios (opt n r)) →
        let m := fun n r => cost (t n) (η n) r (opt n r)
        (Tendsto (fun n => η n / v n) atTop (𝓝 0) →
          Tendsto (fun n => -deriv (deriv (m n)) (p n) / (γ * η n ^ 3 * v n ^ 4))
            atTop (𝓝 (4 / 3))) ∧
        (Tendsto (fun n => v n / η n) atTop (𝓝 0) →
          Tendsto (fun n => -deriv (deriv (m n)) (p n) / (γ * η n ^ 7))
            atTop (𝓝 ((8 / 3 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3))))

private theorem extreme_ratio_zero_rejected : ¬ extremeRatioArena.Law zeroReadout := by
  intro h
  obtain ⟨t, _, ht, _, htlim, _, _⟩ := finite_ratio_audit_sample
  let v := fun n => criticalParameter (t n)
  let η := fun n => v n ^ 2
  have hvpos n : 0 < v n := (critical_parameter (ht n)).1
  have hη n : η n ∈ Ioc (0 : ℝ) 1 :=
    ⟨pow_pos (hvpos n) 2, ((critical_parameter (ht n)).2.1).trans (by norm_num)⟩
  have hroot : Tendsto (fun n => Real.sqrt (1 - t n)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htlim).sqrt
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa [v, criticalParameter] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hroot).div_const 2).sqrt
  have hηlim : Tendsto η atTop (𝓝 0) := by simpa [η] using hv.pow 2
  have hratio : Tendsto (fun n => η n / v n) atTop (𝓝 0) := by
    apply hv.congr
    intro n
    dsimp only [η]
    field_simp [(hvpos n).ne']
  choose opt hopt using fun n => attained_selection (t n) (ht n)
  let select := fun n r => opt n (η n) r
  have hmin n (r : ℝ) (hr : r ∈ Ioo 0 1) :
      select n r ∈ legalRatios ∧
        IsMinOn (fun z => zeroReadout.readout () 1 (t n, η n, r, z)) legalRatios (select n r) := by
    refine ⟨(hopt n (η n) (hη n) r hr).1, fun _ _ => ?_⟩
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hsmall := (h zero_lt_one t η (fun _ => 1 / 2) ht hη
    (fun _ => by norm_num) htlim hηlim select hmin).1
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (4 / 3)) := by
    simpa [zeroReadout, realize] using hsmall hratio
  have hzero := tendsto_nhds_unique hz tendsto_const_nhds
  norm_num at hzero

def extremeRatioSaturationCurvatureFamily :
    Registration extremeRatioArena
      (type_of% @weighted_anchor_share_extreme_ratio_saturation_curvature) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@weighted_anchor_share_extreme_ratio_saturation_curvature, zeroReadout, extreme_ratio_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity extremeRatioArena.Law actual
    zeroReadout extreme_ratio_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def extremeRatioSaturationCurvatureAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_extreme_ratio_saturation_curvature) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature.weighted_anchor_share_extreme_ratio_saturation_curvature.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature.extremeRatioSaturationCurvatureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨extremeRatioArena⟩
  objectArena := .source ⟨extremeRatioArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source extremeRatioArena ⟨extremeRatioSaturationCurvatureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature
