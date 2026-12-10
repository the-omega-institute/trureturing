/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceUniformRatioCurvature
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceUniformRatioCurvature
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: Uniform relative error of attained share curvature across tolerance ratios. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature

/-! The endpoint stationary equation has a smooth coefficient after clearing its
reciprocal factors. Its cubic secants compare the saturation defect and the
minimizing displacement uniformly over the scale ratio. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceUniformRatioCurvature

open AnchoredSamplingUniqueness (legalRatios)
open WeightedToleranceSaturation (critical_mem transformed_order_from_gradient)
open WeightedToleranceJointSaturationCurvature
  (critical_endpoint_gradient endpoint_second endpoint_stationary endpointSecond)
open WeightedToleranceCrossover (allocationCost anchor critical criticalParameter critical_parameter discountDeriv
  endpointDeriv outer profile profileDeriv profile_deriv
  profile_deriv_deriv reciprocal reciprocalDeriv threshold)

private noncomputable def stationaryNumerator (t p x : ℝ) : ℝ :=
  (2 - 3 * x) * profile t p x - x * (1 - x) * profileDeriv t p x + p * anchor t * x ^ 3

private noncomputable def stationaryNumeratorDeriv (t p x : ℝ) : ℝ :=
  -3 * profile t p x + (1 - x) * profileDeriv t p x +
    x * (1 - x) * (t ^ 2 / (8 * Real.sqrt (1 - t * x) ^ 3)) + 3 * p * anchor t * x ^ 2

private theorem stationaryNumerator_origin (t p : ℝ) :
    stationaryNumerator t p 0 = 2 := by
  norm_num [stationaryNumerator, profile]

private theorem stationaryNumerator_hasDerivAt {t p x : ℝ} (hrad : 0 < 1 - t * x) :
    HasDerivAt (stationaryNumerator t p) (stationaryNumeratorDeriv t p x) x := by
  have hid := hasDerivAt_id x
  have hlinear := (hid.const_mul 3).const_sub 2
  have hproduct := hid.mul (hid.const_sub 1)
  have hprofile : HasDerivAt (profile t p) (profileDeriv t p x) x := profile_deriv hrad
  have hprofileDeriv : HasDerivAt (profileDeriv t p)
      (-(t ^ 2) / (8 * Real.sqrt (1 - t * x) ^ 3)) x := profile_deriv_deriv hrad
  unfold stationaryNumerator stationaryNumeratorDeriv
  convert ((hlinear.mul hprofile).sub (hproduct.mul hprofileDeriv)).add
    ((hid.pow 3).const_mul (p * anchor t)) using 1
  · ext y
    rfl
  · simp only [id_eq, Pi.mul_apply, Nat.reduceSub]
    ring

private theorem endpointDeriv_eq {γ q t p x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    endpointDeriv γ q t p x = (8 - 2 * t) / (1 - x) ^ 2 *
      (γ * outer t - q * stationaryNumerator t p x / x ^ 3) := by
  unfold endpointDeriv stationaryNumerator reciprocal reciprocalDeriv
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private theorem profile_small_bounds {t p x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    profile t p x ∈ Icc (13 / 16 : ℝ) 1 ∧ profileDeriv t p x ∈ Icc (-1 : ℝ) 0 ∧
      t ^ 2 / (8 * Real.sqrt (1 - t * x) ^ 3) ∈ Icc (0 : ℝ) 1 := by
  have htx0 : 0 ≤ t * x := mul_nonneg ht.1 hx.1
  have htx : t * x ≤ 1 / 4 := (mul_le_of_le_one_left hx.1 ht.2).trans hx.2
  let d := Real.sqrt (1 - t * x)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd : 3 / 4 ≤ d := by
    change 3 / 4 ≤ Real.sqrt (1 - t * x)
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
  have hd1 : d ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have hdpos : 0 < d := by linarith
  have hd2 : d ^ 2 = 1 - t * x := Real.sq_sqrt (by linarith)
  have hdlin : 1 - t * x ≤ d := by
    rw [← hd2]
    nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd1)]
  have hpt : 0 ≤ p * t := mul_nonneg hp.1 ht.1
  have hpt1 : p * t ≤ 1 := (mul_le_of_le_one_left ht.1 hp.2).trans ht.2
  have hptx : p * t * x ≤ t * x :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht.1 hp.2) hx.1
  have hdiv : t / (4 * d) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * d)).mpr
    linarith [ht.2]
  have hpow : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hd3 : (3 / 4 : ℝ) ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ (by norm_num) hd 3
  refine ⟨?_, ?_, ?_⟩
  · change (1 + d) / 2 - p * t * x / 4 ∈ Icc (13 / 16 : ℝ) 1
    constructor
    · linarith
    · linarith [mul_nonneg hpt hx.1]
  · change -t / (4 * d) - p * t / 4 ∈ Icc (-1 : ℝ) 0
    rw [neg_div]
    exact ⟨by linarith, by linarith [div_nonneg ht.1 (by positivity : 0 ≤ 4 * d)]⟩
  · refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 8 * d ^ 3)).mpr ?_⟩
    nlinarith

private theorem outer_anchor_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    outer t ∈ Icc (1 / 2 : ℝ) 1 ∧ anchor t ∈ Icc (0 : ℝ) 1 := by
  have hs0 := Real.sqrt_nonneg (1 - t)
  have hs1 : Real.sqrt (1 - t) ≤ 1 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith [ht.1])
  unfold anchor outer
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

private theorem stationaryNumerator_bounds {t p x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    stationaryNumerator t p x ∈ Icc (65 / 64 : ℝ) 3 ∧
      |stationaryNumeratorDeriv t p x| ≤ 5 := by
  obtain ⟨hφ, hφ', hφ''⟩ := profile_small_bounds ht hp hx
  have hanchor := (outer_anchor_bounds ht).2
  have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
  have hx1le : 1 - x ≤ 1 := by linarith [hx.1]
  have hxgap : 0 ≤ x * (1 - x) := mul_nonneg hx.1 hx1
  have hxgap_le : x * (1 - x) ≤ x := mul_le_of_le_one_right hx.1 hx1le
  have hweight : 0 ≤ 2 - 3 * x := by linarith [hx.2]
  have hcoupling : p * anchor t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hp.1 hanchor.1, (mul_le_of_le_one_right hp.1 hanchor.2).trans hp.2⟩
  have hxpow : x ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hx.1 hx.2 3
  have hd1 : 0 ≤ -(x * (1 - x) * profileDeriv t p x) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hxgap hφ'.2)
  have hd1le : -(x * (1 - x) * profileDeriv t p x) ≤ x := by
    rw [← mul_neg]
    refine (mul_le_of_le_one_right hxgap ?_).trans hxgap_le
    linarith [hφ'.1]
  have hd2 : 0 ≤ p * anchor t * x ^ 3 := mul_nonneg hcoupling.1 (pow_nonneg hx.1 _)
  have hd2le : p * anchor t * x ^ 3 ≤ (1 / 4 : ℝ) ^ 3 :=
    (mul_le_of_le_one_left (pow_nonneg hx.1 _) hcoupling.2).trans hxpow
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold stationaryNumerator
    have h := mul_le_mul_of_nonneg_left hφ.1 hweight
    linarith [hx.2]
  · unfold stationaryNumerator
    have h := mul_le_mul_of_nonneg_left hφ.2 hweight
    linarith [hx.1, hx.2]
  · let rad := t ^ 2 / (8 * Real.sqrt (1 - t * x) ^ 3)
    have hneg : -1 ≤ (1 - x) * profileDeriv t p x := by
      have h := mul_le_mul_of_nonneg_left hφ'.1 hx1
      linarith [hx.1]
    have hneg0 := mul_nonpos_of_nonneg_of_nonpos hx1 hφ'.2
    have hrad0 : 0 ≤ x * (1 - x) * rad := mul_nonneg hxgap hφ''.1
    have hrad1 : x * (1 - x) * rad ≤ 1 / 4 :=
      ((mul_le_of_le_one_right hxgap hφ''.2).trans hxgap_le).trans hx.2
    have hq0 := mul_nonneg hcoupling.1 (sq_nonneg x)
    have hq1 : p * anchor t * x ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      (mul_le_of_le_one_left (sq_nonneg x) hcoupling.2).trans
        (pow_le_pow_left₀ hx.1 hx.2 2)
    rw [abs_le]
    change -5 ≤ -3 * profile t p x + (1 - x) * profileDeriv t p x +
      x * (1 - x) * rad + 3 * p * anchor t * x ^ 2 ∧
      -3 * profile t p x + (1 - x) * profileDeriv t p x +
        x * (1 - x) * rad + 3 * p * anchor t * x ^ 2 ≤ 5
    exact ⟨by linarith [hφ.2], by linarith [hφ.1]⟩

private theorem stationaryNumerator_close {t p x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    |stationaryNumerator t p x - 2| ≤ 5 * x := by
  have hderiv y (hy : y ∈ Icc (0 : ℝ) (1 / 4)) :
      HasDerivWithinAt (stationaryNumerator t p) (stationaryNumeratorDeriv t p y)
        (Icc (0 : ℝ) (1 / 4)) y := by
    have hty := (mul_le_of_le_one_left hy.1 ht.2).trans hy.2
    exact (stationaryNumerator_hasDerivAt (by linarith : 0 < 1 - t * y)).hasDerivWithinAt
  have hbound y (hy : y ∈ Icc (0 : ℝ) (1 / 4)) : ‖stationaryNumeratorDeriv t p y‖ ≤ 5 := by
    rw [Real.norm_eq_abs]
    exact (stationaryNumerator_bounds ht hp hy).2
  have hzero : (0 : ℝ) ∈ Icc 0 (1 / 4) := by norm_num
  simpa only [Real.norm_eq_abs, stationaryNumerator_origin, sub_zero, abs_of_nonneg hx.1] using
    (convex_Icc (0 : ℝ) (1 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hzero hx

private theorem outer_eq_critical_parameter {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    outer t = 1 - criticalParameter t ^ 2 := by
  have hs : Real.sqrt (1 - t) ≤ 1 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith [ht.1])
  unfold outer criticalParameter
  rw [Real.sq_sqrt (by linarith)]
  ring

private noncomputable def stationaryCoefficient (t p x : ℝ) : ℝ :=
  outer t / stationaryNumerator t p x

private noncomputable def stationaryCoefficientDeriv (t p x : ℝ) : ℝ :=
  - (outer t * stationaryNumeratorDeriv t p x) / stationaryNumerator t p x ^ 2

private theorem stationaryCoefficient_hasDerivAt {t p x : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    HasDerivAt (stationaryCoefficient t p) (stationaryCoefficientDeriv t p x) x := by
  have hty := (mul_le_of_le_one_left hx.1 ht.2).trans hx.2
  have hN : 0 < stationaryNumerator t p x :=
    (by norm_num : (0 : ℝ) < 65 / 64).trans_le (stationaryNumerator_bounds ht hp hx).1.1
  unfold stationaryCoefficient stationaryCoefficientDeriv
  convert (hasDerivAt_const x (outer t)).div
    (stationaryNumerator_hasDerivAt (by linarith : 0 < 1 - t * x)) hN.ne' using 1
  ring

private theorem stationaryCoefficient_bounds {t p x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    stationaryCoefficient t p x ∈ Icc (1 / 6 : ℝ) 1 ∧
      |stationaryCoefficientDeriv t p x| ≤ 5 ∧
      |2 * stationaryCoefficient t p x - 1| ≤ 2 * criticalParameter t ^ 2 + 5 * x := by
  obtain ⟨hN, hN'⟩ := stationaryNumerator_bounds ht hp hx
  have hO := (outer_anchor_bounds ht).1
  have hN1 : 1 ≤ stationaryNumerator t p x := (by norm_num : (1 : ℝ) ≤ 65 / 64).trans hN.1
  have hN0 : 0 < stationaryNumerator t p x := zero_lt_one.trans_le hN1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (le_div_iff₀ hN0).mpr (by linarith [hN.2, hO.1])
  · exact (div_le_iff₀ hN0).mpr (by linarith [hO.2])
  · unfold stationaryCoefficientDeriv
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hO.1),
      abs_of_nonneg (sq_nonneg (stationaryNumerator t p x))]
    apply (div_le_iff₀ (sq_pos_of_pos hN0)).mpr
    have hmul : outer t * |stationaryNumeratorDeriv t p x| ≤ 5 :=
      (mul_le_of_le_one_left (abs_nonneg _) hO.2).trans hN'
    have hN2 : 1 ≤ stationaryNumerator t p x ^ 2 := one_le_pow₀ hN1
    linarith
  · have he : 2 * stationaryCoefficient t p x - 1 =
        (2 * outer t - stationaryNumerator t p x) / stationaryNumerator t p x := by
      unfold stationaryCoefficient
      field_simp [hN0.ne']
    rw [he, abs_div, abs_of_pos hN0]
    apply (div_le_iff₀ hN0).mpr
    have h := abs_sub_le (2 * outer t) 2 (stationaryNumerator t p x)
    have hscale : |2 * outer t - 2| = 2 * criticalParameter t ^ 2 := by
      rw [outer_eq_critical_parameter ht]
      rw [show 2 * (1 - criticalParameter t ^ 2) - 2 = -(2 * criticalParameter t ^ 2) by ring]
      rw [abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
    rw [hscale, abs_sub_comm (2 : ℝ)] at h
    have hB := stationaryNumerator_close ht hp hx
    have hpos : 0 ≤ 2 * criticalParameter t ^ 2 + 5 * x :=
      add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) hx.1)
    calc
      |2 * outer t - stationaryNumerator t p x| ≤ 2 * criticalParameter t ^ 2 + 5 * x := by linarith
      _ ≤ _ := le_mul_of_one_le_right hpos hN1

private theorem minimizing_ratio_small {γ η t p : ℝ} {z : ℝ × ℝ}
    (hγ : 0 < γ) (hη : η ∈ Ioc (0 : ℝ) (1 / 1024)) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hz : z ∈ legalRatios)
    (hm : IsMinOn (allocationCost γ η t p) legalRatios z) :
    z.1 ∈ Ioo (0 : ℝ) (1 / 4) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have hη' : η ∈ Ioc (0 : ℝ) 1 := ⟨hη.1, hη.2.trans (by norm_num)⟩
  have hx : z.1 ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.1.trans_le hz.2.2⟩
  have hq : 0 ≤ γ * η ^ 3 := mul_nonneg hγ.le (pow_nonneg hη.1.le _)
  have hstat := endpoint_stationary hγ hη' ht hp hz hm
  have hquarter : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hquarter' : (1 / 4 : ℝ) ∈ Icc 0 (1 / 4) := by norm_num
  have hηcube : η ^ 3 ≤ (1 / 1024 : ℝ) ^ 3 := pow_le_pow_left₀ hη.1.le hη.2 3
  have hnumerator := (stationaryNumerator_bounds ht' hp hquarter').1
  have hO := (outer_anchor_bounds ht').1
  have hprod := mul_le_mul hηcube hnumerator.2
    ((by norm_num : (0 : ℝ) ≤ 65 / 64).trans hnumerator.1) (by norm_num : (0 : ℝ) ≤ (1 / 1024) ^ 3)
  have hbracket : 0 < outer t - η ^ 3 * stationaryNumerator t p (1 / 4) / (1 / 4) ^ 3 := by
    norm_num at hprod ⊢
    linarith [hO.1]
  have hpositive : 0 < endpointDeriv γ (γ * η ^ 3) t p (1 / 4) := by
    rw [endpointDeriv_eq hquarter, show
      γ * outer t - γ * η ^ 3 * stationaryNumerator t p (1 / 4) / (1 / 4) ^ 3 =
        γ * (outer t - η ^ 3 * stationaryNumerator t p (1 / 4) / (1 / 4) ^ 3) by ring]
    exact mul_pos (div_pos (by linarith [ht.2]) (by norm_num)) (mul_pos hγ hbracket)
  exact ⟨hx.1, (transformed_order_from_gradient ht hp hq hγ hquarter hx hstat).1.mp hpositive⟩

private noncomputable def stationaryTolerance (t p x : ℝ) : ℝ :=
  x ^ 3 * stationaryCoefficient t p x

private noncomputable def stationaryToleranceDeriv (t p x : ℝ) : ℝ :=
  3 * x ^ 2 * (stationaryCoefficient t p x + x * stationaryCoefficientDeriv t p x / 3)

private theorem stationaryTolerance_hasDerivAt {t p x : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    HasDerivAt (stationaryTolerance t p) (stationaryToleranceDeriv t p x) x := by
  unfold stationaryTolerance stationaryToleranceDeriv
  convert ((hasDerivAt_id x).pow 3).mul
    (stationaryCoefficient_hasDerivAt ht hp hx) using 1
  · ext y
    rfl
  · simp only [Pi.pow_apply, id_eq, Nat.reduceSub]
    ring

private theorem minimizing_tolerance_eq {γ η t p x : ℝ}
    (hγ : 0 < γ) (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) (1 / 4))
    (hstat : endpointDeriv γ (γ * η ^ 3) t p x = 0) :
    η ^ 3 = stationaryTolerance t p x := by
  have hN : 0 < stationaryNumerator t p x :=
    (by norm_num : (0 : ℝ) < 65 / 64).trans_le
      (stationaryNumerator_bounds (Ioc_subset_Icc_self ht) hp (Ioo_subset_Icc_self hx)).1.1
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  rw [endpointDeriv_eq hx'] at hstat
  have hscale : (8 - 2 * t) / (1 - x) ^ 2 ≠ 0 := by
    exact (div_pos (by linarith [ht.2]) (sq_pos_of_pos (sub_pos.mpr hx'.2))).ne'
  have he := (mul_eq_zero.mp hstat).resolve_left hscale
  unfold stationaryTolerance stationaryCoefficient
  field_simp [hx.1.ne', hN.ne'] at he ⊢
  apply mul_left_cancel₀ hγ.ne'
  linarith only [he]

private theorem stationaryTolerance_secant {t p a b : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Ioo (0 : ℝ) (1 / 4)) (hb : b ∈ Ioo (0 : ℝ) (1 / 4)) (hab : a ≤ b) :
    ∃ y ∈ Icc a b, stationaryTolerance t p b - stationaryTolerance t p a =
      (b ^ 3 - a ^ 3) *
        (stationaryCoefficient t p y + y * stationaryCoefficientDeriv t p y / 3) := by
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    exact ⟨a, ⟨le_rfl, le_rfl⟩, by ring⟩
  have hw (y : ℝ) (hy : y ∈ Icc a b) : y ∈ Icc (0 : ℝ) (1 / 4) :=
    ⟨ha.1.le.trans hy.1, hy.2.trans hb.2.le⟩
  have hcont : ContinuousOn (stationaryTolerance t p) (Icc a b) := by
    intro y hy
    exact (stationaryTolerance_hasDerivAt ht hp (hw y hy)).continuousAt.continuousWithinAt
  have hpow (y : ℝ) (_ : y ∈ Ioo a b) :
      HasDerivAt (fun z : ℝ => z ^ 3) (3 * y ^ 2) y := by
    change HasDerivAt (id ^ (3 : ℕ)) (3 * y ^ 2) y
    simpa using (hasDerivAt_id y).pow 3
  obtain ⟨y, hy, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (stationaryTolerance t p) (stationaryToleranceDeriv t p) hlt hcont
    (fun _ hz => stationaryTolerance_hasDerivAt ht hp (hw _ (Ioo_subset_Icc_self hz)))
    (fun z : ℝ => z ^ 3) (fun z : ℝ => 3 * z ^ 2) (continuous_id.pow 3).continuousOn hpow
  refine ⟨y, Ioo_subset_Icc_self hy, ?_⟩
  have hypos : 0 < y := ha.1.trans hy.1
  apply mul_right_cancel₀ (by positivity : 3 * y ^ 2 ≠ 0)
  unfold stationaryToleranceDeriv at h
  linear_combination -h

private theorem critical_tolerance_mul_threshold {t p : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hcsmall : critical t ∈ Icc (0 : ℝ) (1 / 4)) :
    threshold (criticalParameter t) * stationaryTolerance t p (critical t) = 1 := by
  let c := critical t
  let v := criticalParameter t
  have hc : c ∈ Ioo (0 : ℝ) 1 := critical_mem ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have hN := (stationaryNumerator_bounds ht' hp hcsmall).1.1
  have hNpos : 0 < stationaryNumerator t p c :=
    (by norm_num : (0 : ℝ) < 65 / 64).trans_le hN
  have hgrad := critical_endpoint_gradient (γ := (1 : ℝ)) (η := (1 : ℝ)) (p := p) ht
  change endpointDeriv 1 (1 * 1 ^ 3) t p c =
    (8 - 2 * t) * 1 * (1 - v ^ 2) / (1 - c) ^ 2 * (1 - 1 ^ 3 * threshold v) at hgrad
  simp only [one_pow, mul_one, one_mul] at hgrad
  rw [endpointDeriv_eq hc, one_mul, one_mul, ← outer_eq_critical_parameter ht'] at hgrad
  have hscale : (8 - 2 * t) / (1 - c) ^ 2 ≠ 0 :=
    (div_pos (by linarith [ht.2]) (sq_pos_of_pos (sub_pos.mpr hc.2))).ne'
  have he : outer t - stationaryNumerator t p c / c ^ 3 =
      outer t * (1 - threshold v) := by
    apply mul_left_cancel₀ hscale
    calc
      _ = (8 - 2 * t) * outer t / (1 - c) ^ 2 * (1 - threshold v) := hgrad
      _ = _ := by ring
  have hcancel : threshold v * (c ^ 3 * outer t) = stationaryNumerator t p c := by
    field_simp [hc.1.ne'] at he
    linear_combination he
  unfold stationaryTolerance stationaryCoefficient
  change threshold v * (c ^ 3 * (outer t / stationaryNumerator t p c)) = 1
  field_simp [hNpos.ne']
  linarith only [hcancel]

private theorem minimizing_ratio_rate {η t p x : ℝ}
    (hη : 0 < η) (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) (1 / 4)) (heq : η ^ 3 = stationaryTolerance t p x) :
    x < 2 * η ∧
      |x / ((2 : ℝ) ^ ((1 : ℝ) / 3) * η) - 1| ≤
        5 * x + 2 * criticalParameter t ^ 2 := by
  have hx' : x ∈ Icc (0 : ℝ) (1 / 4) := Ioo_subset_Icc_self hx
  obtain ⟨hA, _, _⟩ := stationaryCoefficient_bounds ht hp hx'
  have hc : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hcube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hηcube : 0 < η ^ 3 := pow_pos hη 3
  have hx6 : x ^ 3 ≤ 6 * η ^ 3 := by
    unfold stationaryTolerance at heq
    have h := mul_le_mul_of_nonneg_left hA.1 (pow_nonneg hx.1.le 3)
    linarith only [heq, h]
  have hlt : x < 2 * η := by
    apply (pow_lt_pow_iff_left₀ hx.1.le (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow]
    linarith only [hx6, hηcube]
  let u := x / ((2 : ℝ) ^ ((1 : ℝ) / 3) * η)
  have hu : 0 < u := div_pos hx.1 (mul_pos hc hη)
  have hO := (outer_anchor_bounds ht).1
  have hOpos : 0 < outer t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hO.1
  have hNpos : 0 < stationaryNumerator t p x := (by norm_num : (0 : ℝ) < 65 / 64).trans_le
    (stationaryNumerator_bounds ht hp hx').1.1
  have hueq : u ^ 3 = stationaryNumerator t p x / (2 * outer t) := by
    dsimp [u]
    rw [div_pow, mul_pow, hcube]
    unfold stationaryTolerance stationaryCoefficient at heq
    field_simp [hOpos.ne', hη.ne', hNpos.ne'] at heq ⊢
    linear_combination -heq
  have huabs : |u - 1| ≤ |u ^ 3 - 1| := by
    rw [show u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ u ^ 2 + u + 1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [hu.le])
  have hbound : |u ^ 3 - 1| ≤ 5 * x + 2 * criticalParameter t ^ 2 := by
    have htwo : 0 < 2 * outer t := mul_pos (by norm_num) hOpos
    rw [hueq, div_sub_one htwo.ne', abs_div, abs_of_pos htwo]
    apply (div_le_iff₀ htwo).mpr
    have h := abs_sub_le (stationaryNumerator t p x) 2 (2 * outer t)
    have ho : |2 - 2 * outer t| = 2 * criticalParameter t ^ 2 := by
      rw [outer_eq_critical_parameter ht, show
        2 - 2 * (1 - criticalParameter t ^ 2) = 2 * criticalParameter t ^ 2 by ring]
      exact abs_of_nonneg (by positivity)
    rw [ho] at h
    have hclose := stationaryNumerator_close ht hp hx'
    have hnonneg : 0 ≤ 5 * x + 2 * criticalParameter t ^ 2 :=
      add_nonneg (mul_nonneg (by norm_num) hx.1.le) (mul_nonneg (by norm_num) (sq_nonneg _))
    calc
      |stationaryNumerator t p x - 2 * outer t| ≤ 5 * x + 2 * criticalParameter t ^ 2 := by
        linarith
      _ ≤ _ := le_mul_of_one_le_right hnonneg (by linarith [hO.1])
  exact ⟨hlt, huabs.trans hbound⟩

private noncomputable def hessianMultiplier (t p x : ℝ) : ℝ :=
  1 + x * stationaryCoefficientDeriv t p x / (3 * stationaryCoefficient t p x)

private theorem hessianMultiplier_close {t p x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    |hessianMultiplier t p x - 1| ≤ 10 * x := by
  obtain ⟨hA, hD, _⟩ := stationaryCoefficient_bounds ht hp hx
  have hApos : 0 < 3 * stationaryCoefficient t p x := by linarith [hA.1]
  unfold hessianMultiplier
  rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_nonneg hx.1, abs_of_pos hApos]
  apply (div_le_iff₀ hApos).mpr
  calc
    x * |stationaryCoefficientDeriv t p x| ≤ x * 5 := mul_le_mul_of_nonneg_left hD hx.1
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hA.1 hx.1
      nlinarith only [h]

private theorem endpointSecond_eq {γ η t p x : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) (1 / 4))
    (hηeq : η ^ 3 = stationaryTolerance t p x) :
    endpointSecond γ (γ * η ^ 3) t p x = 3 * γ * (8 - 2 * t) * outer t *
      hessianMultiplier t p x / (x * (1 - x) ^ 2) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have hx' : x ∈ Icc (0 : ℝ) (1 / 4) := Ioo_subset_Icc_self hx
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have htx := (mul_le_of_le_one_left hx.1.le ht.2).trans hx.2.le
  have hN : 0 < stationaryNumerator t p x :=
    (by norm_num : (0 : ℝ) < 65 / 64).trans_le (stationaryNumerator_bounds ht' hp hx').1.1
  have hO : 0 < outer t :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (outer_anchor_bounds ht').1.1
  have hηN : η ^ 3 = x ^ 3 * (outer t / stationaryNumerator t p x) := hηeq
  let q := γ * η ^ 3
  let L := 8 - 2 * t
  let G := fun y => L / (1 - y) ^ 2 * (γ * outer t - q * (stationaryNumerator t p y / y ^ 3))
  have hderivN := stationaryNumerator_hasDerivAt (t := t) (p := p) (x := x) (by linarith)
  have hderiv :=
    ((hasDerivAt_const x L).div (((hasDerivAt_id x).const_sub 1).pow 2) (pow_ne_zero 2 hx1.ne')).mul
      ((hasDerivAt_const x (γ * outer t)).sub
        ((hderivN.div ((hasDerivAt_id x).pow 3) (pow_ne_zero 3 hx.1.ne')).const_mul q))
  have hG : HasDerivAt G (3 * γ * L * outer t * hessianMultiplier t p x /
      (x * (1 - x) ^ 2)) x := by
    convert hderiv using 1
    · ext y
      rfl
    · simp only [id_eq, Pi.pow_apply, Nat.reduceSub]
      dsimp [q]
      rw [hηN]
      unfold hessianMultiplier stationaryCoefficient stationaryCoefficientDeriv
      field_simp [hx.1.ne', hx1.ne', hN.ne', hO.ne']
      ring
  have heq : endpointDeriv γ q t p =ᶠ[𝓝 x] G := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans (by norm_num)⟩
    dsimp [G, L]
    rw [endpointDeriv_eq hy1]
    ring
  have hF := hG.congr_of_eventuallyEq heq
  have hxopen : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  exact (endpoint_second ht hxopen).unique hF

private theorem abs_log_le_two_mul_abs_sub_one {x : ℝ} (hx : 1 / 2 ≤ x) :
    |Real.log x| ≤ 2 * |x - 1| := by
  have hxpos : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx
  have hd := abs_nonneg (x - 1)
  have hupper := (Real.log_le_sub_one_of_pos hxpos).trans (le_abs_self _)
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
  rw [Real.log_inv, inv_eq_one_div, div_sub_one hxpos.ne'] at hinv
  have hbound : (1 - x) / x ≤ 2 * |x - 1| := by
    apply (div_le_iff₀ hxpos).mpr
    calc
      1 - x ≤ |x - 1| := by simpa [abs_sub_comm] using (le_abs_self (1 - x))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hx hd]
  exact abs_le.mpr ⟨by linarith only [hinv.trans hbound], by linarith only [hupper, hd]⟩

private theorem abs_sub_one_le_two_mul_abs_log {x : ℝ} (hx : 0 < x)
    (hsmall : |Real.log x| ≤ 1 / 2) : |x - 1| ≤ 2 * |Real.log x| := by
  rcases le_total x 1 with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [Real.log_le_sub_one_of_pos hx, neg_abs_le (Real.log x), abs_nonneg (Real.log x)]
  · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv, inv_eq_one_div, div_sub_one hx.ne'] at hinv
    have hrat : (x - 1) / x ≤ |Real.log x| := by
      rw [show (x - 1) / x = -((1 - x) / x) by ring]
      linarith [le_abs_self (Real.log x)]
    have hprod := (div_le_iff₀ hx).mp hrat
    have htwo : x ≤ 2 := by
      have hb := mul_le_mul_of_nonneg_right hsmall hx.le
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      x - 1 ≤ |Real.log x| * x := hprod
      _ ≤ 2 * |Real.log x| := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left htwo (abs_nonneg (Real.log x))

private theorem stationaryTolerance_secant_multiplier {t p c x r : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) (1 / 4)) (hx : x ∈ Ioo (0 : ℝ) (1 / 4))
    (hcR : c ≤ r) (hxR : x ≤ r) :
    ∃ E : ℝ, |E - 1| ≤ 2 * criticalParameter t ^ 2 + (25 / 3) * r ∧
      stationaryTolerance t p x - stationaryTolerance t p c =
        (x - c) * (x ^ 2 + x * c + c ^ 2) * E / 2 := by
  let M := fun y => stationaryCoefficient t p y + y * stationaryCoefficientDeriv t p y / 3
  have hchoose :
      ∃ y ∈ Icc (0 : ℝ) (1 / 4), y ≤ r ∧
        stationaryTolerance t p x - stationaryTolerance t p c = (x ^ 3 - c ^ 3) * M y := by
    rcases le_total c x with h | h
    · obtain ⟨y, hy, heq⟩ := stationaryTolerance_secant ht hp hc hx h
      exact ⟨y, ⟨hc.1.le.trans hy.1, hy.2.trans hx.2.le⟩, hy.2.trans hxR, heq⟩
    · obtain ⟨y, hy, heq⟩ := stationaryTolerance_secant ht hp hx hc h
      refine ⟨y, ⟨hx.1.le.trans hy.1, hy.2.trans hc.2.le⟩, hy.2.trans hcR, ?_⟩
      dsimp [M]
      linear_combination -heq
  obtain ⟨y, hy, hyR, he⟩ := hchoose
  obtain ⟨_, hD, hA⟩ := stationaryCoefficient_bounds ht hp hy
  refine ⟨2 * M y, ?_, ?_⟩
  · have hd : |2 * y * stationaryCoefficientDeriv t p y / 3| ≤ (10 / 3) * y := by
      rw [abs_div, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hy.1),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hD hy.1]
    calc
      |2 * M y - 1| =
          |(2 * stationaryCoefficient t p y - 1) +
            2 * y * stationaryCoefficientDeriv t p y / 3| := by
              congr 1
              dsimp [M]
              ring
      _ ≤ |2 * stationaryCoefficient t p y - 1| +
          |2 * y * stationaryCoefficientDeriv t p y / 3| := abs_add_le ..
      _ ≤ 2 * criticalParameter t ^ 2 + (25 / 3) * r := by linarith
  · rw [he]
    ring

private theorem discountDeriv_factor {t x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    let v := criticalParameter t
    discountDeriv t x = (8 - 2 * t) * outer t * (1 + v) * (x + v * (1 - x)) *
      (x - critical t) / (x ^ 2 * (1 - x) ^ 2) := by
  dsimp only
  let v := criticalParameter t
  obtain ⟨hv, _, hscale, _⟩ := critical_parameter ht
  have hv1 : 0 < 1 + v := by positivity
  have hc : critical t = v / (1 + v) := rfl
  have htO : t = 4 * v ^ 2 * outer t := by
    rw [outer_eq_critical_parameter (Ioc_subset_Icc_self ht)]
    exact hscale
  unfold discountDeriv
  rw [hc]
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne', hv1.ne']
  linear_combination -(8 - 2 * t) * (1 - x) ^ 2 * (1 + v) * htO

private theorem stationary_displacement {η t p x E : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hcsmall : critical t ∈ Icc (0 : ℝ) (1 / 4))
    (hx : 0 < x) (hE : 0 < E) (hstat : η ^ 3 = stationaryTolerance t p x)
    (hsecant : stationaryTolerance t p x - stationaryTolerance t p (critical t) =
      (x - critical t) * (x ^ 2 + x * critical t + critical t ^ 2) * E / 2) :
    let c := critical t
    let δ := 1 - η ^ 3 * threshold (criticalParameter t)
    x - c = -(2 * δ * c ^ 3 * stationaryCoefficient t p c) /
      ((x ^ 2 + x * c + c ^ 2) * E) := by
  dsimp only
  let c := critical t
  let f := stationaryTolerance t p c
  have hc : 0 < c := (critical_mem ht).1
  have hthreshold : threshold (criticalParameter t) * f = 1 :=
    critical_tolerance_mul_threshold ht hp hcsmall
  have hS : 0 < x ^ 2 + x * c + c ^ 2 := by positivity
  apply (eq_div_iff (mul_pos hS hE).ne').mpr
  rw [show -(2 * (1 - η ^ 3 * threshold (criticalParameter t)) * c ^ 3 *
      stationaryCoefficient t p c) = -(2 * (1 - η ^ 3 * threshold (criticalParameter t)) * f) by
        dsimp only [f, stationaryTolerance]
        ring]
  rw [← hstat] at hsecant
  calc
    _ = 2 * (η ^ 3 - f) := by linarith only [hsecant]
    _ = _ := by linear_combination -2 * η ^ 3 * hthreshold

private noncomputable def curvatureMultiplier (t p x a E : ℝ) : ℝ :=
  let v := criticalParameter t
  let c := critical t
  let U := (x + v * (1 - x)) / (a + v)
  let W := (x ^ 2 + x * c + c ^ 2) / (a ^ 2 + a * v + v ^ 2)
  (8 - 2 * t) / 8 * outer t * (2 * stationaryCoefficient t p x) * U ^ 2 *
    (2 * stationaryCoefficient t p c) ^ 2 /
    ((1 + v) ^ 4 * (1 - x) ^ 2 * W ^ 2 * E ^ 2 * hessianMultiplier t p x)

private theorem curvature_factor {γ η t p x a E : ℝ}
    (hγ : 0 < γ) (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) (1 / 4)) (hcsmall : critical t ∈ Icc (0 : ℝ) (1 / 4))
    (ha : 0 < a) (hacube : a ^ 3 = 2 * η ^ 3) (hE : 0 < E)
    (hJ : 0 < hessianMultiplier t p x) (hstat : η ^ 3 = stationaryTolerance t p x)
    (hsecant : stationaryTolerance t p x - stationaryTolerance t p (critical t) =
      (x - critical t) * (x ^ 2 + x * critical t + critical t ^ 2) * E / 2) :
    let v := criticalParameter t
    let δ := 1 - η ^ 3 * threshold v
    let s := a / v
    (γ * η ^ 3) ^ 2 * discountDeriv t x ^ 2 / endpointSecond γ (γ * η ^ 3) t p x =
      γ * v ^ 7 * δ ^ 2 * (2 * s ^ 3 * (s + 1) ^ 2 / (3 * (1 + s + s ^ 2) ^ 2)) *
        curvatureMultiplier t p x a E := by
  dsimp only
  let v := criticalParameter t
  let c := critical t
  let L := 8 - 2 * t
  let O := outer t
  let A := stationaryCoefficient t p x
  let B := stationaryCoefficient t p c
  let J := hessianMultiplier t p x
  have hJne : J ≠ 0 := hJ.ne'
  let δ := 1 - η ^ 3 * threshold v
  let N := x + v * (1 - x)
  let S := x ^ 2 + x * c + c ^ 2
  let Q := a ^ 2 + a * v + v ^ 2
  let s := a / v
  have hv : 0 < v := (critical_parameter ht).1
  have hc : 0 < c := (critical_mem ht).1
  have hv1 : 0 < 1 + v := by positivity
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hL : 0 < L := by dsimp [L]; linarith [ht.2]
  have hO : 0 < O := (by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (outer_anchor_bounds (Ioc_subset_Icc_self ht)).1.1
  have hS : 0 < S := by have := hx.1; dsimp [S]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hav : 0 < a + v := by positivity
  have hxopen : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hd : discountDeriv t x = L * O * (1 + v) * N * (x - c) / (x ^ 2 * (1 - x) ^ 2) :=
    discountDeriv_factor ht hxopen
  have hH : endpointSecond γ (γ * η ^ 3) t p x = 3 * γ * L * O * J / (x * (1 - x) ^ 2) :=
    endpointSecond_eq ht hp hx hstat
  have hD : x - c = -(2 * δ * c ^ 3 * B) / (S * E) :=
    stationary_displacement ht hp hcsmall hx.1 hE hstat hsecant
  have hq : η ^ 3 / x ^ 3 = A := by
    apply (div_eq_iff (pow_ne_zero 3 hx.1.ne')).mpr
    rw [mul_comm]
    exact hstat
  have hc6 : c ^ 6 * (1 + v) ^ 2 = v ^ 6 / (1 + v) ^ 4 := by
    change (v / (1 + v)) ^ 6 * (1 + v) ^ 2 = _
    field_simp [hv1.ne']
  have hprofile : v ^ 7 * (2 * s ^ 3 * (s + 1) ^ 2 / (3 * (1 + s + s ^ 2) ^ 2)) =
      2 * a ^ 3 * v ^ 6 * (a + v) ^ 2 / (3 * Q ^ 2) := by
    have hsum : s + 1 = (a + v) / v := by
      dsimp [s]
      field_simp [hv.ne']
    have hquad : 1 + s + s ^ 2 = Q / v ^ 2 := by
      dsimp [s, Q]
      field_simp [hv.ne']
      ring
    rw [hsum, hquad]
    dsimp only [s]
    field_simp [hv.ne', hQ.ne']
  change _ = γ * v ^ 7 * δ ^ 2 * (2 * s ^ 3 * (s + 1) ^ 2 / (3 * (1 + s + s ^ 2) ^ 2)) * _
  rw [hd, hH, hD, show γ * v ^ 7 * δ ^ 2 *
    (2 * s ^ 3 * (s + 1) ^ 2 / (3 * (1 + s + s ^ 2) ^ 2)) =
    γ * δ ^ 2 * (v ^ 7 * (2 * s ^ 3 * (s + 1) ^ 2 / (3 * (1 + s + s ^ 2) ^ 2))) by ring, hprofile]
  have hηsplit : η ^ 3 * (η ^ 3 / x ^ 3) = a ^ 3 / 2 * A := by rw [hq, hacube]; ring
  calc
    _ = γ * L * O * (η ^ 3 * (η ^ 3 / x ^ 3)) * (c ^ 6 * (1 + v) ^ 2) *
          N ^ 2 * 4 * δ ^ 2 * B ^ 2 / (3 * (1 - x) ^ 2 * S ^ 2 * E ^ 2 * J) := by
      field_simp [hγ.ne', hL.ne', hO.ne', hx.1.ne', hx1.ne', hS.ne', hE.ne', hJne]
      ring
    _ = _ := by
      rw [hηsplit, hc6]
      change _ = γ * δ ^ 2 * (2 * a ^ 3 * v ^ 6 * (a + v) ^ 2 / (3 * Q ^ 2)) *
        (L / 8 * O * (2 * A) * (N / (a + v)) ^ 2 * (2 * B) ^ 2 /
          ((1 + v) ^ 4 * (1 - x) ^ 2 * (S / Q) ^ 2 * E ^ 2 * J))
      field_simp [hv1.ne', hx1.ne', hav.ne', hQ.ne', hS.ne', hE.ne', hJne]
      ring

private theorem numerator_ratio_close {h v x a : ℝ}
    (hh : 0 ≤ h) (hv : 0 < v) (ha : 0 < a) (hx : 0 ≤ x) (hxsmall : x ≤ 2 * h)
    (hxrate : |x / a - 1| ≤ 10 * h) :
    |(x + v * (1 - x)) / (a + v) - 1| ≤ 12 * h := by
  have hav : 0 < a + v := add_pos ha hv
  have hdiff : |x - a| ≤ 10 * h * a := by
    rwa [div_sub_one ha.ne', abs_div, abs_of_pos ha, div_le_iff₀ ha] at hxrate
  rw [div_sub_one hav.ne', abs_div, abs_of_pos hav, div_le_iff₀ hav]
  rw [show x + v * (1 - x) - (a + v) = (x - a) - v * x by ring]
  calc
    _ ≤ |x - a| + |v * x| := by
      simpa [abs_sub_comm (0 : ℝ)] using abs_sub_le (x - a) 0 (v * x)
    _ ≤ 10 * h * a + v * (2 * h) := by
      rw [abs_of_nonneg (mul_nonneg hv.le hx)]
      exact add_le_add hdiff (mul_le_mul_of_nonneg_left hxsmall hv.le)
    _ ≤ _ := by nlinarith [mul_nonneg hh ha.le, mul_nonneg hh hv.le]

private theorem quadratic_ratio_close {h v x a c : ℝ}
    (hh : 0 ≤ h) (hsmall : h ≤ 1 / 1024)
    (hv : 0 < v) (ha : 0 < a) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hxrate : |x / a - 1| ≤ 10 * h) (hcrate : |c / v - 1| ≤ h) :
    |(x ^ 2 + x * c + c ^ 2) / (a ^ 2 + a * v + v ^ 2) - 1| ≤ 21 * h := by
  let Q := a ^ 2 + a * v + v ^ 2
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hl : 0 ≤ 1 - 10 * h := by linarith
  have hu : 0 ≤ 1 + 10 * h := by linarith
  have hx' := abs_le.mp hxrate
  have hc' := abs_le.mp hcrate
  have hxl : (1 - 10 * h) * a ≤ x := by
    apply (le_div_iff₀ ha).mp
    linarith [hx'.1]
  have hxu : x ≤ (1 + 10 * h) * a := by
    apply (div_le_iff₀ ha).mp
    linarith [hx'.2]
  have hcl : (1 - 10 * h) * v ≤ c := by
    apply (le_div_iff₀ hv).mp
    linarith [hc'.1]
  have hcu : c ≤ (1 + 10 * h) * v := by
    apply (div_le_iff₀ hv).mp
    linarith [hc'.2]
  have hQl : (1 - 10 * h) ^ 2 * Q ≤ x ^ 2 + x * c + c ^ 2 := by
    calc
      _ = ((1 - 10 * h) * a) ^ 2 + ((1 - 10 * h) * a) * ((1 - 10 * h) * v) +
          ((1 - 10 * h) * v) ^ 2 := by dsimp [Q]; ring
      _ ≤ _ := by
        gcongr
  have hQu : x ^ 2 + x * c + c ^ 2 ≤ (1 + 10 * h) ^ 2 * Q := by
    calc
      _ ≤ ((1 + 10 * h) * a) ^ 2 + ((1 + 10 * h) * a) * ((1 + 10 * h) * v) +
          ((1 + 10 * h) * v) ^ 2 := by
        gcongr
      _ = _ := by dsimp [Q]; ring
  change |(x ^ 2 + x * c + c ^ 2) / Q - 1| ≤ 21 * h
  have hsq : 100 * h ^ 2 ≤ h := by
    nlinarith [mul_nonneg hh (show 0 ≤ 1 - 100 * h by linarith)]
  apply abs_le.mpr
  constructor
  · linarith [(le_div_iff₀ hQ).mpr hQl, sq_nonneg h]
  · linarith [(div_le_iff₀ hQ).mpr hQu]

private theorem curvatureMultiplier_bound {h t p x a E : ℝ}
    (hh : 0 ≤ h) (hsmall : h ≤ 1 / 1024)
    (hL : |(8 - 2 * t) / 8 - 1| ≤ h) (hO : |outer t - 1| ≤ h)
    (hA : |2 * stationaryCoefficient t p x - 1| ≤ 12 * h)
    (hv : criticalParameter t ≤ h) (hx : 0 ≤ x) (hxsmall : x ≤ 2 * h)
    (hU : |(x + criticalParameter t * (1 - x)) / (a + criticalParameter t) - 1| ≤ 12 * h)
    (hB : |2 * stationaryCoefficient t p (critical t) - 1| ≤ 7 * h)
    (hW : |(x ^ 2 + x * critical t + critical t ^ 2) /
      (a ^ 2 + a * criticalParameter t + criticalParameter t ^ 2) - 1| ≤ 21 * h)
    (hE : |E - 1| ≤ 19 * h) (hJ : |hessianMultiplier t p x - 1| ≤ 20 * h)
    (hv0 : 0 ≤ criticalParameter t) :
    |curvatureMultiplier t p x a E - 1| ≤ 640 * h := by
  let L := (8 - 2 * t) / 8
  let O := outer t
  let A := 2 * stationaryCoefficient t p x
  let V := 1 + criticalParameter t
  let G := 1 - x
  let U := (x + criticalParameter t * (1 - x)) / (a + criticalParameter t)
  let B := 2 * stationaryCoefficient t p (critical t)
  let W := (x ^ 2 + x * critical t + critical t ^ 2) /
    (a ^ 2 + a * criticalParameter t + criticalParameter t ^ 2)
  let J := hessianMultiplier t p x
  have bound {z k : ℝ} (hk : k ≤ 21) (hz : |z - 1| ≤ k * h) :
      0 < z ∧ |Real.log z| ≤ 2 * (k * h) := by
    have hz' : 1 / 2 ≤ z := by
      linarith [(abs_le.mp hz).1, mul_le_mul_of_nonneg_right hk hh]
    exact ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le hz',
      (abs_log_le_two_mul_abs_sub_one hz').trans
        (mul_le_mul_of_nonneg_left hz (by norm_num))⟩
  have hV : |V - 1| ≤ h := by
    dsimp [V]
    simpa [abs_of_nonneg hv0] using hv
  have hG : |G - 1| ≤ 2 * h := by
    dsimp [G]
    simpa [abs_of_nonneg hx] using hxsmall
  obtain ⟨hLpos, hLlog⟩ := bound (z := L) (k := 1) (by norm_num) (by simpa using hL)
  obtain ⟨hOpos, hOlog⟩ := bound (z := O) (k := 1) (by norm_num) (by simpa using hO)
  obtain ⟨hApos, hAlog⟩ := bound (z := A) (by norm_num : (12 : ℝ) ≤ 21) hA
  obtain ⟨hVpos, hVlog⟩ := bound (by norm_num : (1 : ℝ) ≤ 21) (by simpa using hV)
  obtain ⟨hGpos, hGlog⟩ := bound (by norm_num : (2 : ℝ) ≤ 21) hG
  obtain ⟨hUpos, hUlog⟩ := bound (z := U) (by norm_num : (12 : ℝ) ≤ 21) hU
  obtain ⟨hBpos, hBlog⟩ := bound (z := B) (by norm_num : (7 : ℝ) ≤ 21) hB
  obtain ⟨hWpos, hWlog⟩ := bound (z := W) (by norm_num : (21 : ℝ) ≤ 21) hW
  obtain ⟨hEpos, hElog⟩ := bound (by norm_num : (19 : ℝ) ≤ 21) hE
  obtain ⟨hJpos, hJlog⟩ := bound (z := J) (by norm_num : (20 : ℝ) ≤ 21) hJ
  let T := curvatureMultiplier t p x a E
  change |T - 1| ≤ 640 * h
  have hT : T = L * O * A * U ^ 2 * B ^ 2 / (V ^ 4 * G ^ 2 * W ^ 2 * E ^ 2 * J) := rfl
  have hTpos : 0 < T := by rw [hT]; positivity
  have hTlog : Real.log T = Real.log L + Real.log O + Real.log A + 2 * Real.log U +
      2 * Real.log B - (4 * Real.log V + 2 * Real.log G + 2 * Real.log W +
        2 * Real.log E + Real.log J) := by
    rw [hT]
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow, Nat.cast_ofNat]
  have bounds {z a : ℝ} (hz : |Real.log z| ≤ a) := abs_le.mp hz
  have hlog : |Real.log T| ≤ 320 * h := by
    rw [hTlog, abs_le]
    constructor <;> linarith only
      [(bounds hLlog).1, (bounds hLlog).2, (bounds hOlog).1, (bounds hOlog).2,
        (bounds hAlog).1, (bounds hAlog).2, (bounds hUlog).1, (bounds hUlog).2,
        (bounds hBlog).1, (bounds hBlog).2, (bounds hVlog).1, (bounds hVlog).2,
        (bounds hGlog).1, (bounds hGlog).2, (bounds hWlog).1, (bounds hWlog).2,
        (bounds hElog).1, (bounds hElog).2, (bounds hJlog).1, (bounds hJlog).2]
  have hlogSmall : |Real.log T| ≤ 1 / 2 := hlog.trans (by linarith)
  linarith only [abs_sub_one_le_two_mul_abs_log hTpos hlogSmall, hlog]

/-- A relative error uniform over all positive tolerance-to-critical scale ratios.
The exact defect factor allows zero curvature at the saturation tie. -/
theorem weighted_anchor_share_uniform_ratio_saturation_curvature {γ : ℝ} (hγ : 0 < γ) :
    let readCost := fun input : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) =>
      allocationCost γ input.2.1 input.1 input.2.2.1 input.2.2.2
    let cost := fun t η r z => readCost (t, η, r, z)
    ∀ {η t p : ℝ} {opt : ℝ → ℝ × ℝ},
      η ∈ Ioc 0 1 → t ∈ Ioc 0 1 → p ∈ Ioo 0 1 →
      (∀ r ∈ Ioo 0 1, opt r ∈ legalRatios ∧ IsMinOn (cost t η r) legalRatios (opt r)) →
      criticalParameter t + η ≤ 1 / 1024 →
      let v := criticalParameter t
      let δ := 1 - η ^ 3 * threshold v
      let s := (2 : ℝ) ^ ((1 : ℝ) / 3) * η / v
      let m := fun r => cost t η r (opt r)
      ∃ R : ℝ, |R| ≤ 640 * (v + η) ∧
        -deriv (deriv m) p =
          γ * v ^ 7 * δ ^ 2 * (2 * s ^ 3 * (s + 1) ^ 2 / (3 * (1 + s + s ^ 2) ^ 2)) *
            (1 + R) := by
  intro readCost cost η t p opt hη ht hp hopt hsmall
  dsimp only [cost, readCost] at hopt ⊢
  let v := criticalParameter t
  let c := critical t
  let x := (opt p).1
  let h := v + η
  let a := (2 : ℝ) ^ ((1 : ℝ) / 3) * η
  obtain ⟨hv, _, hscale, _⟩ := critical_parameter ht
  change 0 < v at hv
  change h ≤ 1 / 1024 at hsmall
  have hvh : v ≤ h := le_add_of_nonneg_right hη.1.le
  have hηh : η ≤ h := le_add_of_nonneg_left hv.le
  have hh : 0 ≤ h := hv.le.trans hvh
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have hp' : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp
  have ha : 0 < a := mul_pos (by positivity) hη.1
  have hacube : a ^ 3 = 2 * η ^ 3 := by
    dsimp [a]
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc0 : 0 < c := (critical_mem ht).1
  have hv1 : 0 < 1 + v := by positivity
  have hcle : c ≤ v := by
    change v / (1 + v) ≤ v
    exact div_le_self hv.le (by linarith)
  have hc : c ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨hc0, (hcle.trans (hvh.trans hsmall)).trans_lt (by norm_num)⟩
  obtain ⟨hz, hm⟩ := hopt p hp
  have hx : x ∈ Ioo (0 : ℝ) (1 / 4) :=
    minimizing_ratio_small hγ ⟨hη.1, hηh.trans hsmall⟩ ht hp' hz hm
  have hstationary := endpoint_stationary hγ hη ht hp' hz hm
  have hstat : η ^ 3 = stationaryTolerance t p x :=
    minimizing_tolerance_eq hγ ht hp' hx hstationary
  obtain ⟨hxη, hxrate⟩ := minimizing_ratio_rate hη.1 ht' hp' hx hstat
  have hxsmall : x ≤ 2 * h := hxη.le.trans (by linarith only [hηh])
  have hvsq : v ^ 2 ≤ v := by
    nlinarith [mul_nonneg hv.le (show 0 ≤ 1 - v by linarith)]
  have hxrate' : |x / a - 1| ≤ 10 * h := by
    change |x / a - 1| ≤ 5 * x + 2 * v ^ 2 at hxrate
    exact hxrate.trans (by dsimp [h]; linarith)
  have hcrate : |c / v - 1| ≤ h := by
    have he : c / v - 1 = -(v / (1 + v)) := by
      change (v / (1 + v)) / v - 1 = _
      field_simp [hv.ne', hv1.ne']
      ring
    rw [he, abs_neg, abs_of_nonneg (div_nonneg hv.le hv1.le)]
    exact hcle.trans hvh
  obtain ⟨E, hE, hsecant⟩ :=
    stationaryTolerance_secant_multiplier ht' hp' hc hx (hcle.trans (by linarith)) hxsmall
  have hE' : |E - 1| ≤ 19 * h := by
    change |E - 1| ≤ 2 * v ^ 2 + (25 / 3) * (2 * h) at hE
    exact hE.trans (by linarith)
  have hEpos : 0 < E := by linarith [(abs_le.mp hE').1]
  have hJ : |hessianMultiplier t p x - 1| ≤ 20 * h :=
    (hessianMultiplier_close ht' hp' (Ioo_subset_Icc_self hx)).trans (by linarith)
  have hJpos : 0 < hessianMultiplier t p x := by linarith [(abs_le.mp hJ).1]
  have hL : |(8 - 2 * t) / 8 - 1| ≤ h := by
    have ht4 : t / 4 ≤ v ^ 2 := by
      change t = 4 * v ^ 2 * (1 - v ^ 2) at hscale
      rw [hscale]
      nlinarith [sq_nonneg (v ^ 2)]
    rw [show (8 - 2 * t) / 8 - 1 = -(t / 4) by ring, abs_neg,
      abs_of_nonneg (div_nonneg ht.1.le (by norm_num))]
    exact ht4.trans (hvsq.trans hvh)
  have hO : |outer t - 1| ≤ h := by
    rw [outer_eq_critical_parameter ht', show
      1 - criticalParameter t ^ 2 - 1 = -(v ^ 2) by dsimp only [v]; ring]
    simpa [abs_of_nonneg (sq_nonneg v)] using hvsq.trans hvh
  have hA : |2 * stationaryCoefficient t p x - 1| ≤ 12 * h :=
    (stationaryCoefficient_bounds ht' hp' (Ioo_subset_Icc_self hx)).2.2.trans (by
      change 2 * v ^ 2 + 5 * x ≤ 12 * h
      linarith)
  have hB : |2 * stationaryCoefficient t p c - 1| ≤ 7 * h :=
    (stationaryCoefficient_bounds ht' hp' (Ioo_subset_Icc_self hc)).2.2.trans (by
      change 2 * v ^ 2 + 5 * c ≤ 7 * h
      linarith)
  have hT := curvatureMultiplier_bound hh hsmall hL hO hA hvh hx.1.le hxsmall
    (numerator_ratio_close hh hv ha hx.1.le hxsmall hxrate') hB
    (quadratic_ratio_close hh hsmall hv ha hx.1.le hc0.le hxrate' hcrate) hE' hJ hv.le
  refine ⟨curvatureMultiplier t p x a E - 1, hT, ?_⟩
  rw [add_sub_cancel,
    (WeightedToleranceJointSaturationCurvature.curvature_in_ratio hγ hη ht hp hopt hstationary).2]
  exact curvature_factor hγ ht hp' hx (Ioo_subset_Icc_self hc) ha hacube hEpos hJpos hstat hsecant

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceUniformRatioCurvature
