import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Dependent observations of the original cost in the joint curvature factorization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling
open WeightedToleranceJointSaturationCurvature
  (weighted_anchor_share_extreme_ratio_saturation_curvature
    weighted_anchor_share_finite_ratio_saturation_curvature
    weighted_anchor_share_joint_saturation_curvature)
open WeightedToleranceCrossover
  (allocationCost bracket critical criticalParameter critical_parameter discount_pos endpoint
    endpoint_sub s scaledThreshold scaledThreshold_continuousAt threshold)
open WeightedToleranceSaturation (allocation_attains_at_outer_endpoint critical_mem)
open WeightedToleranceSaturationCurvatureRate (weighted_anchor_share_saturation_curvature_rate)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Set
open scoped Topology

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling
namespace WeightedToleranceJointSaturationCurvature

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ
    (fun _ => ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ γ a => allocationCost γ a.2.1 a.1 a.2.2.1 a.2.2.2)
    (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R :=
    ∀ {γ : ℝ}, 0 < γ →
    let readCost := R.readout () γ
    let cost := fun t η r z => readCost (t, η, r, z)
    ∀ (t η p : ℕ → ℝ),
      (∀ n, t n ∈ Ioc 0 1) → (∀ n, η n ∈ Ioc 0 1) → (∀ n, p n ∈ Ioo 0 1) →
      Tendsto t atTop (𝓝 0) →
      let v := fun n => criticalParameter (t n)
      let δ := fun n => 1 - η n ^ 3 * threshold (v n)
      Tendsto δ atTop (𝓝 0) →
      ∀ (opt : ℕ → ℝ → ℝ × ℝ),
        (∀ n, ∀ r ∈ Ioo 0 1,
          opt n r ∈ legalRatios ∧ IsMinOn (cost (t n) (η n) r) legalRatios (opt n r)) →
        let m := fun n r => cost (t n) (η n) r (opt n r)
        ∃ vCoeff tCoeff : ℕ → ℝ,
          Tendsto vCoeff atTop (𝓝 (8 / 27)) ∧ Tendsto tCoeff atTop (𝓝 (1 / 432)) ∧
          ∀ᶠ n in atTop, -deriv (deriv (m n)) (p n) = γ * v n ^ 7 * δ n ^ 2 * vCoeff n ∧
            -deriv (deriv (m n)) (p n) = γ * t n ^ ((7 : ℝ) / 2) * δ n ^ 2 * tCoeff n

private theorem attained_selection (t : ℝ) (ht : t ∈ Ioc 0 1) :
    ∃ opt : ℝ → ℝ → ℝ × ℝ, ∀ η ∈ Ioc 0 1, ∀ r ∈ Ioo 0 1,
      opt η r ∈ legalRatios ∧ IsMinOn (allocationCost 1 η t r) legalRatios (opt η r) := by
  classical
  have h (η r : ℝ) : ∃ z : ℝ × ℝ, η ∈ Ioc 0 1 → r ∈ Ioo 0 1 →
      z ∈ legalRatios ∧ IsMinOn (allocationCost 1 η t r) legalRatios z := by
    by_cases hdom : η ∈ Ioc 0 1 ∧ r ∈ Ioo 0 1
    · obtain ⟨z, hz, hm⟩ := (allocation_attains_at_outer_endpoint zero_lt_one hdom.1 ht
        (Ioo_subset_Icc_self hdom.2)).1
      exact ⟨z, fun _ _ => ⟨hz, hm⟩⟩
    · exact ⟨(0, 0), fun hη hr => (hdom ⟨hη, hr⟩).elim⟩
  choose opt hopt using h
  exact ⟨opt, fun η hη r hr => hopt η r hη hr⟩

private theorem sample_sequences :
    ∃ t η : ℕ → ℝ,
      (∀ n, t n ∈ Ioc 0 1) ∧ (∀ n, η n ∈ Ioc 0 1) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ n, 1 - η n ^ 3 * threshold (criticalParameter (t n)) ≠ 0) ∧
      Tendsto (fun n => 1 - η n ^ 3 * threshold (criticalParameter (t n))) atTop (𝓝 0) := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let k (n : ℕ) : ℝ := (threshold (criticalParameter (t n)))⁻¹ ^ ((1 : ℝ) / 3)
  let η (n : ℕ) : ℝ := k n / (1 + t n)
  have ht (n : ℕ) : t n ∈ Ioc 0 1 :=
    ⟨by dsimp [t]; positivity, by
      apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
      linarith only [Nat.cast_nonneg (α := ℝ) n]⟩
  have htlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hk n : k n ∈ Ioo 0 1 ∧ 1 - k n ^ 3 * threshold (criticalParameter (t n)) = 0 := by
    obtain ⟨opt, hopt⟩ := attained_selection (t n) (ht n)
    have h := weighted_anchor_share_saturation_curvature_rate zero_lt_one (ht n)
      opt hopt (1 / 2) (by norm_num)
    exact ⟨h.1, h.2.1⟩
  have hden n : 0 < 1 + t n := by linarith only [(ht n).1]
  have hη n : η n ∈ Ioc 0 1 :=
    ⟨div_pos (hk n).1.1 (hden n),
      (div_le_one (hden n)).2 (by linarith only [(hk n).1.2, (ht n).1])⟩
  have hdef n : 1 - η n ^ 3 * threshold (criticalParameter (t n)) =
      1 - 1 / (1 + t n) ^ 3 := by
    have he := sub_eq_zero.mp (hk n).2
    dsimp [η]
    rw [div_pow, div_mul_eq_mul_div, ← he]
  have hpos n : 0 < 1 - 1 / (1 + t n) ^ 3 := by
    apply sub_pos.mpr ((div_lt_one (pow_pos (hden n) 3)).2 ?_)
    exact one_lt_pow₀ (by linarith only [(ht n).1]) (by decide)
  refine ⟨t, η, ht, hη, htlim, fun n => hdef n ▸ (hpos n).ne', ?_⟩
  have h₁ : Tendsto (fun n => (1 + t n) ^ 3) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add htlim).pow 3
  have h₂ : Tendsto (fun n => 1 - 1 / (1 + t n) ^ 3) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div h₁ one_ne_zero)
  exact h₂.congr fun n => (hdef n).symm

private def sample : ℝ × ℝ := ((1 + critical 1) / 2, 1)

private theorem unit_scale : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private theorem sample_legal : sample.1 ∈ Ioo 0 1 := by
  have hc := critical_mem unit_scale
  exact ⟨by dsimp [sample]; linarith only [hc.1], by dsimp [sample]; linarith only [hc.2]⟩

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨t, η, ht, hη, htlim, hδ, hδlim⟩ := sample_sequences
  choose opt hopt using fun n => attained_selection (t n) (ht n)
  let select := fun n r => opt n (η n) r
  have hmin n (r : ℝ) (hr : r ∈ Ioo 0 1) :
      select n r ∈ legalRatios ∧
        IsMinOn (fun z => zeroReadout.readout () 1 (t n, η n, r, z)) legalRatios (select n r) := by
    refine ⟨(hopt n (η n) (hη n) r hr).1, fun _ _ => ?_⟩
    change (0 : ℝ) ≤ 0
    exact le_rfl
  obtain ⟨vCoeff, _, hvCoeff, _, he⟩ := h zero_lt_one t η (fun _ => 1 / 2) ht hη
    (fun _ => by norm_num) htlim hδlim select hmin
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (8 / 27)) := by
    refine hvCoeff.congr' ?_
    filter_upwards [he] with n hn
    have hv := (WeightedToleranceCrossover.critical_parameter (ht n)).1.ne'
    have hn' : criticalParameter (t n) ^ 7 *
        (1 - η n ^ 3 * threshold (criticalParameter (t n))) ^ 2 * vCoeff n = 0 := by
      simpa [zeroReadout, realize] using hn.1.symm
    exact (mul_eq_zero.mp hn').resolve_left (mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ (hδ n)))
  have := tendsto_nhds_unique hz tendsto_const_nhds
  norm_num at this

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hs := endpoint_sub (γ := 1) (q := 1) (p₁ := 0) (p₂ := 1) unit_scale
    (by norm_num) (by norm_num) zero_le_one zero_le_one sample_legal
  have hlt : endpoint 1 1 1 1 sample.1 < endpoint 1 1 1 0 sample.1 := by
    apply sub_pos.mp
    rw [hs]
    simpa using discount_pos unit_scale sample_legal
  cases i
  refine ⟨1, (1, 1, 1, sample), (1, 1, 0, sample), ?_⟩
  change allocationCost 1 1 1 1 sample ≠ allocationCost 1 1 1 0 sample
  simpa only [allocationCost, endpoint, sample, one_pow, mul_one, one_mul] using hlt.ne

def jointSaturationCurvatureFamily :
    Registration arena (type_of% @weighted_anchor_share_joint_saturation_curvature) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_share_joint_saturation_curvature, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def jointSaturationCurvatureAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_joint_saturation_curvature) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature.weighted_anchor_share_joint_saturation_curvature.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature.jointSaturationCurvatureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨jointSaturationCurvatureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature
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

private def finiteRatioArena : Arena where
  signature := signature
  Law R :=
    ∀ {γ : ℝ}, 0 < γ →
    let readCost := R.readout () γ
    let cost := fun t η r z => readCost (t, η, r, z)
    ∀ (t η p : ℕ → ℝ),
      (∀ n, t n ∈ Ioc 0 1) → (∀ n, η n ∈ Ioc 0 1) → (∀ n, p n ∈ Ioo 0 1) →
      Tendsto t atTop (𝓝 0) →
      let v := fun n => criticalParameter (t n)
      let δ := fun n => 1 - η n ^ 3 * threshold (v n)
      ∀ (ℓ : ℝ), 0 < ℓ → Tendsto (fun n => η n / v n) atTop (𝓝 ℓ) →
      let s := (2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ
      ∀ (opt : ℕ → ℝ → ℝ × ℝ),
        (∀ n, ∀ r ∈ Ioo 0 1,
          opt n r ∈ legalRatios ∧ IsMinOn (cost (t n) (η n) r) legalRatios (opt n r)) →
        let m := fun n r => cost (t n) (η n) r (opt n r)
        ∃ A : ℕ → ℝ,
          Tendsto A atTop (𝓝 ((2 / 3 : ℝ) * s ^ 3 * (s + 1) ^ 2 / (1 + s + s ^ 2) ^ 2)) ∧
          ∀ᶠ n in atTop, -deriv (deriv (m n)) (p n) = γ * v n ^ 7 * δ n ^ 2 * A n

private theorem finite_ratio_audit_sample :
    ∃ t η : ℕ → ℝ,
      (∀ n, t n ∈ Ioc 0 1) ∧ (∀ n, η n ∈ Ioc 0 1) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n => η n / criticalParameter (t n)) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, 1 - η n ^ 3 * threshold (criticalParameter (t n)) ≠ 0 := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let v (n : ℕ) := criticalParameter (t n)
  have ht (n : ℕ) : t n ∈ Ioc 0 1 :=
    ⟨by dsimp [t]; positivity, by
      apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
      linarith only [Nat.cast_nonneg (α := ℝ) n]⟩
  have htlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hvpos (n : ℕ) : 0 < v n := (critical_parameter (ht n)).1
  have hvlt (n : ℕ) : v n < 1 :=
    lt_of_not_ge fun h => by
      have hsq := (critical_parameter (ht n)).2.1
      change v n ^ 2 ≤ 1 / 2 at hsq
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ v n + 1 by linarith)]
  have hratio : Tendsto (fun n => v n / criticalParameter (t n)) atTop (𝓝 1) := by
    simpa only [show ∀ n, v n / criticalParameter (t n) = 1 from
      fun n => div_self (hvpos n).ne'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hsqrt : Tendsto (fun n => Real.sqrt (1 - t n)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htlim).sqrt
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa [v, criticalParameter] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt).div_const 2).sqrt
  have hscale (n : ℕ) : v n ^ 3 * threshold (v n) = scaledThreshold (v n) := by
    unfold threshold scaledThreshold bracket
    rw [mul_add]
    congr 1
    field_simp [(hvpos n).ne', (sub_pos.mpr (hvlt n)).ne']
  have hK : Tendsto (fun n => scaledThreshold (v n)) atTop (𝓝 2) := by
    have hc := (scaledThreshold_continuousAt (v := 0) (by norm_num [s]) (by norm_num)).tendsto.comp hv
    simpa [Function.comp_def, show scaledThreshold 0 = 2 by norm_num [scaledThreshold, s]] using hc
  have hδ : Tendsto (fun n => 1 - v n ^ 3 * threshold (v n)) atTop (𝓝 (-1)) := by
    convert ((tendsto_const_nhds (x := (1 : ℝ))).sub hK) using 1
    · ext n
      rw [hscale n]
    · norm_num
  exact ⟨t, v, ht, fun n => ⟨hvpos n, (hvlt n).le⟩, htlim, hratio,
    hδ.eventually_ne (by norm_num)⟩

private theorem finite_ratio_zero_rejected : ¬ finiteRatioArena.Law zeroReadout := by
  intro h
  obtain ⟨t, η, ht, hη, htlim, hratio, hδ⟩ := finite_ratio_audit_sample
  choose opt hopt using fun n => attained_selection (t n) (ht n)
  let select := fun n r => opt n (η n) r
  have hmin n (r : ℝ) (hr : r ∈ Ioo 0 1) :
      select n r ∈ legalRatios ∧
        IsMinOn (fun z => zeroReadout.readout () 1 (t n, η n, r, z)) legalRatios (select n r) := by
    refine ⟨(hopt n (η n) (hη n) r hr).1, fun _ _ => ?_⟩
    change (0 : ℝ) ≤ 0
    exact le_rfl
  obtain ⟨A, hA, he⟩ := h zero_lt_one t η (fun _ => 1 / 2) ht hη
    (fun _ => by norm_num) htlim 1 zero_lt_one hratio select hmin
  let s := (2 : ℝ) ^ ((1 : ℝ) / 3) * 1
  have hpos : 0 < (2 / 3 : ℝ) * s ^ 3 * (s + 1) ^ 2 / (1 + s + s ^ 2) ^ 2 := by
    dsimp [s]
    positivity
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
      (𝓝 ((2 / 3 : ℝ) * s ^ 3 * (s + 1) ^ 2 / (1 + s + s ^ 2) ^ 2)) := by
    refine hA.congr' ?_
    filter_upwards [he, hδ] with n hn hδn
    have hv := (WeightedToleranceCrossover.critical_parameter (ht n)).1.ne'
    have hn' : criticalParameter (t n) ^ 7 *
        (1 - η n ^ 3 * threshold (criticalParameter (t n))) ^ 2 * A n = 0 := by
      simpa [zeroReadout, realize] using hn.symm
    exact (mul_eq_zero.mp hn').resolve_left (mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hδn))
  exact hpos.ne' (tendsto_nhds_unique hz tendsto_const_nhds)

def finiteRatioSaturationCurvatureFamily :
    Registration finiteRatioArena
      (type_of% @weighted_anchor_share_finite_ratio_saturation_curvature) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@weighted_anchor_share_finite_ratio_saturation_curvature, zeroReadout, finite_ratio_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity finiteRatioArena.Law actual
    zeroReadout finite_ratio_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def finiteRatioSaturationCurvatureAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_finite_ratio_saturation_curvature) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature.weighted_anchor_share_finite_ratio_saturation_curvature.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature.finiteRatioSaturationCurvatureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨finiteRatioArena⟩
  objectArena := .source ⟨finiteRatioArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source finiteRatioArena ⟨finiteRatioSaturationCurvatureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature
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
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature.weighted_anchor_share_extreme_ratio_saturation_curvature.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature.extremeRatioSaturationCurvatureFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature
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

end WeightedToleranceJointSaturationCurvature
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling
