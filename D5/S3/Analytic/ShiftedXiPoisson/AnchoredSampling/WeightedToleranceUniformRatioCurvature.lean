/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceUniformRatioCurvature
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceUniformRatioCurvature
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: Uniform relative error of attained share curvature across tolerance ratios. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature

/-! The endpoint stationary equation has a smooth coefficient after clearing its
reciprocal factors. Its cubic secants compare the saturation defect and the
minimizing displacement uniformly over the scale ratio. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceUniformRatioCurvature

open WeightedToleranceCrossover (anchor criticalParameter endpointDeriv outer profile profileDeriv profile_deriv
  profile_deriv_deriv reciprocal reciprocalDeriv)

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

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceUniformRatioCurvature
