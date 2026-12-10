import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceUniformRatioCurvature
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature

/-! Dependence of the uniform share-curvature estimate on the attained cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling
open WeightedToleranceUniformRatioCurvature
  (weighted_anchor_share_uniform_ratio_saturation_curvature)
open WeightedToleranceCrossover (criticalParameter critical_parameter threshold)
open WeightedToleranceJointSaturationCurvature (critical_parameter_tendsto)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Set
open scoped Topology

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling
namespace WeightedToleranceUniformRatioCurvature

open Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature
  (actual attained_selection dependence finite_ratio_audit_sample signature zeroReadout)

private def uniformRatioArena : Arena where
  signature := signature
  Law R :=
    ∀ {γ η t p : ℝ} {opt : ℝ → ℝ × ℝ},
      0 < γ → η ∈ Ioc 0 1 → t ∈ Ioc 0 1 → p ∈ Ioo 0 1 →
      let readCost := R.readout () γ
      let cost := fun r z => readCost (t, η, r, z)
      (∀ r ∈ Ioo 0 1, opt r ∈ legalRatios ∧ IsMinOn (cost r) legalRatios (opt r)) →
      criticalParameter t + η ≤ 1 / 1024 →
      let v := criticalParameter t
      let δ := 1 - η ^ 3 * threshold v
      let s := (2 : ℝ) ^ ((1 : ℝ) / 3) * η / v
      let m := fun r => cost r (opt r)
      ∃ R : ℝ, |R| ≤ 640 * (v + η) ∧
        -deriv (deriv m) p =
          γ * v ^ 7 * δ ^ 2 * (2 * s ^ 3 * (s + 1) ^ 2 / (3 * (1 + s + s ^ 2) ^ 2)) *
            (1 + R)

private theorem uniform_ratio_zero_rejected : ¬ uniformRatioArena.Law zeroReadout := by
  intro h
  obtain ⟨t, η, ht, hη, htlim, hratio, hδ⟩ := finite_ratio_audit_sample
  let v := fun n => criticalParameter (t n)
  have hv : Tendsto v atTop (𝓝 0) := critical_parameter_tendsto htlim
  have hvpos n : 0 < v n := (critical_parameter (ht n)).1
  have hηlim : Tendsto η atTop (𝓝 0) := by
    have hprod : Tendsto (fun n => η n / v n * v n) atTop (𝓝 0) := by
      simpa using hratio.mul hv
    exact hprod.congr fun n => div_mul_cancel₀ _ (hvpos n).ne'
  have hsmall : ∀ᶠ n in atTop, v n + η n ≤ 1 / 1024 := by
    have hsum : Tendsto (fun n => v n + η n) atTop (𝓝 0) := by simpa using hv.add hηlim
    exact (hsum.eventually_lt_const (by norm_num)).mono fun _ hn => hn.le
  obtain ⟨n, hnsmall, hnδ⟩ := (hsmall.and hδ).exists
  obtain ⟨opt, hopt⟩ := attained_selection (t n) (ht n)
  have hmin (r : ℝ) (hr : r ∈ Ioo 0 1) :
      opt (η n) r ∈ legalRatios ∧
        IsMinOn (fun z => zeroReadout.readout () 1 (t n, η n, r, z)) legalRatios (opt (η n) r) := by
    refine ⟨(hopt (η n) (hη n) r hr).1, fun _ _ => ?_⟩
    change (0 : ℝ) ≤ 0
    exact le_rfl
  obtain ⟨R, hR, he⟩ := h zero_lt_one (hη n) (ht n) (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
    hmin hnsmall
  let s := (2 : ℝ) ^ ((1 : ℝ) / 3) * η n / v n
  have hs : 0 < s := div_pos (mul_pos (by positivity) (hη n).1) (hvpos n)
  have hRpos : 0 < 1 + R := by linarith [(abs_le.mp hR).1]
  have he' : 0 = v n ^ 7 * (1 - η n ^ 3 * threshold (v n)) ^ 2 *
      (2 * s ^ 3 * (s + 1) ^ 2 / (3 * (1 + s + s ^ 2) ^ 2)) * (1 + R) := by
    simpa only [zeroReadout, realize, deriv_const', deriv_const, neg_zero, one_mul] using he
  have hpositive : 0 < v n ^ 7 * (1 - η n ^ 3 * threshold (v n)) ^ 2 *
      (2 * s ^ 3 * (s + 1) ^ 2 / (3 * (1 + s + s ^ 2) ^ 2)) * (1 + R) := by
    have hδpos := sq_pos_of_ne_zero hnδ
    have := hvpos n
    positivity
  exact hpositive.ne' he'.symm

def uniformRatioSaturationCurvatureFamily :
    Registration uniformRatioArena
      (type_of% @weighted_anchor_share_uniform_ratio_saturation_curvature) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@weighted_anchor_share_uniform_ratio_saturation_curvature,
      zeroReadout, uniform_ratio_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity uniformRatioArena.Law actual
    zeroReadout uniform_ratio_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def uniformRatioSaturationCurvatureAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_uniform_ratio_saturation_curvature) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceUniformRatioCurvature.weighted_anchor_share_uniform_ratio_saturation_curvature.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceUniformRatioCurvature.uniformRatioSaturationCurvatureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨uniformRatioArena⟩
  objectArena := .source ⟨uniformRatioArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source uniformRatioArena ⟨uniformRatioSaturationCurvatureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceUniformRatioCurvature
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WeightedToleranceUniformRatioCurvature
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling
