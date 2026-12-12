/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/RelativeProfileStability
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/RelativeProfileStability
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Sharp relative excess for the centered moving-cap profile. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathSampleLocalization

/-! The tangent residual of the inverse cube bounds the relative optimizer error. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RelativeProfileStability

open Set Filter Topology AllPathWeakGap ProfileHalfGap SaturatedMovingCapWeakGap
open private centered_minimum_lower from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap
open private pos_part_sq_tangent from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap
open private negative_optimizer_scale from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathSampleLocalization

private noncomputable def poleResidual (r : ℝ) : ℝ := 1 / r ^ 3 + 3 * r - 4

private theorem pole_residual_factor {r : ℝ} (hr : 0 < r) :
    poleResidual r = (r - 1) ^ 2 * ((3 * r ^ 2 + 2 * r + 1) / r ^ 3) := by
  unfold poleResidual
  field_simp [hr.ne']
  ring

private theorem pole_residual_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ poleResidual r := by
  rw [pole_residual_factor hr]
  positivity

private theorem relative_distance {r e : ℝ} (hr : 0 < r) (h : poleResidual r ≤ 4 * e) :
    (r - 1) ^ 2 ≤ (16 / 9) * e * (1 + e) := by
  have he : 0 ≤ e := by linarith only [h,pole_residual_nonneg hr]
  have hPole : 0 ≤ 1 / r ^ 3 := by positivity
  have hR : r ≤ 4 * (1 + e) / 3 := by
    unfold poleResidual at h
    linarith only [h,hPole]
  have hG : 3 * (r - 1) ^ 2 ≤ r * poleResidual r := by
    rw [pole_residual_factor hr]
    apply (le_of_mul_le_mul_right · (pow_pos hr 3))
    field_simp [hr.ne']
    have hNum : 3 * r ^ 2 ≤ 3 * r ^ 2 + 2 * r + 1 := by linarith only [hr]
    have hMul := mul_le_mul_of_nonneg_left hNum (sq_nonneg (r - 1))
    nlinarith only [hMul]
  have hUp := mul_le_mul_of_nonneg_left h hr.le
  have hBound := mul_le_mul_of_nonneg_right hR (show 0 ≤ 4 * e by positivity)
  linarith only [hG,hUp,hBound]

private theorem radial_value_le_tangent {w z : ℝ} :
    (max 0 (z - w)) ^ 2 - (max 0 (-w)) ^ 2 ≤ 2 * z * max 0 (z - w) := by
  have h := pos_part_sq_tangent w 0 z
  simp only [zero_sub] at h
  linarith only [h]

private theorem profile_bounds {A b D w y z : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hD : 0 < D) (hy : 0 < y) (hz : 0 < z)
    (hs : 2 * z ^ 4 * (A * z + D * max 0 (z - w)) = 3 * b) :
    centeredProfile A b D w z ≤ 4 * b / z ^ 3 ∧
      (b / z ^ 3) * poleResidual (y / z) ≤
        centeredProfile A b D w y - centeredProfile A b D w z := by
  have hSlope : 2 * A * z + 2 * D * max 0 (z - w) = 3 * b / z ^ 4 := by
    apply (eq_div_iff (pow_ne_zero 4 hz.ne')).2
    linear_combination hs
  have hGrad := congrArg (fun value : ℝ => value * z) hSlope
  have hMul : (3 * b / z ^ 4) * z = 3 * b / z ^ 3 := by
    field_simp [hz.ne']
  rw [hMul] at hGrad
  constructor
  · have hRad := mul_le_mul_of_nonneg_left (radial_value_le_tangent (w := w) (z := z)) hD.le
    have hAnchor := mul_nonneg hA.le (sq_nonneg z)
    calc
      centeredProfile A b D w z ≤ A * z ^ 2 + b / z ^ 3 + D * (2 * z * max 0 (z - w)) :=
        add_le_add_right hRad _
      _ ≤ (2 * A * z + 2 * D * max 0 (z - w)) * z + b / z ^ 3 := by
        nlinarith only [hAnchor]
      _ = 4 * b / z ^ 3 := by rw [hGrad]; ring
  · have hPole :
        (b / z ^ 3) * poleResidual (y / z) =
          b / y ^ 3 - b / z ^ 3 + (3 * b / z ^ 4) * (y - z) := by
      unfold poleResidual
      field_simp [hy.ne',hz.ne']
      ring
    have hRad := mul_nonneg hD.le (pos_part_sq_tangent w y z)
    have hAnchor := mul_nonneg hA.le (sq_nonneg (y - z))
    rw [hPole, ← hSlope]
    unfold centeredProfile
    linarith only [hRad,hAnchor]

private theorem negative_profile_exact {A b D w z r : ℝ} (hw : w < 0) (hz : 0 < z)
    (hr : 0 < r) (hs : 2 * z ^ 4 * (A * z + D * max 0 (z - w)) = 3 * b) :
    centeredProfile A b D w z = 4 * b / z ^ 3 - (A + D) * z ^ 2 ∧
    centeredProfile A b D w (r * z) - centeredProfile A b D w z =
      (b / z ^ 3) * poleResidual r + (A + D) * z ^ 2 * (r - 1) ^ 2 := by
  have hShift : 0 < z - w := sub_pos.mpr (hw.trans hz)
  have hShift' : 0 < r * z - w := sub_pos.mpr (hw.trans (mul_pos hr hz))
  have hW : 0 < -w := neg_pos.mpr hw
  rw [max_eq_right hShift.le] at hs
  have hBal : (2 * (A + D) * z - 2 * D * w) * z = 3 * b / z ^ 3 := by
    apply (eq_div_iff (pow_ne_zero 3 hz.ne')).2
    linear_combination hs
  constructor
  · unfold centeredProfile
    rw [max_eq_right hShift.le, max_eq_right hW.le]
    linear_combination hBal
  · unfold centeredProfile poleResidual
    rw [max_eq_right hShift.le,max_eq_right hShift'.le,max_eq_right hW.le]
    have hTerm : b / (r * z) ^ 3 = (b / z ^ 3) * (1 / r ^ 3) := by
      field_simp [hz.ne',hr.ne']
    rw [hTerm]
    have hOne := congrArg (fun value : ℝ => value * (r - 1)) hBal
    linear_combination hOne

/-- The inverse-cube tangent residual gives the sharp, offset-independent relative gap. -/
theorem sharp_relative_profile_stability :
    let readProfile := fun input : ℝ × ℝ × ℝ × ℝ × ℝ =>
      let (A,b,D,w,y) := input
      centeredProfile A b D w y
    ∀ {A b D : ℝ}, 0 < A → 0 < b → 0 < D →
    let F (w y : ℝ) := readProfile (A,b,D,w,y)
    let P (w : ℝ) := sInf (F w '' Ioi 0)
    ∃ z : ℝ → ℝ,
      (∀ w, 0 < z w ∧ 0 < P w ∧ F w (z w) = P w ∧
        ∀ y > 0, let r := y / z w
          let e := (F w y - P w) / P w
          (1 / r ^ 3 + 3 * r - 4) / 4 ≤ e ∧ (r - 1) ^ 2 ≤ (16 / 9) * e * (1 + e)) ∧
      ∀ r > 0, Tendsto (fun w => (F w (r * z w) - P w) / P w)
        atBot (𝓝 ((1 / r ^ 3 + 3 * r - 4) / 4)) := by
  intro readProfile A b D hA hb hD F P
  obtain ⟨z,hz,_,_⟩ := centered_profile_optimizer hA hb hD
  have hzPos (w : ℝ) : 0 < z w := (hz w).1.1
  have hMin (w : ℝ) : F w (z w) = P w := (hz w).2.2.1
  obtain ⟨hk,hBalance⟩ := fifth_root_balance hA hb
  have hP (w : ℝ) : 0 < P w :=
    (show 0 < (5 / 3 : ℝ) * A * ((3 * b / (2 * A)) ^ ((5 : ℝ)⁻¹)) ^ 2 by positivity).trans_le
      (centered_minimum_lower hA hD.le hk hBalance)
  refine ⟨z,?_,?_⟩
  · intro w
    refine ⟨hzPos w,hP w,hMin w,?_⟩
    intro y hy r e
    have hr : 0 < r := div_pos hy (hzPos w)
    obtain ⟨hUpper,hLower⟩ := profile_bounds hA hb hD hy (hzPos w) (hz w).2.1
    change F w (z w) ≤ _ at hUpper
    change _ ≤ F w y - F w (z w) at hLower
    rw [hMin] at hUpper hLower
    change (b / (z w) ^ 3) * poleResidual r ≤ F w y - P w at hLower
    have hG : poleResidual r ≤ 4 * e := by
      dsimp [e]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (hP w)).2
      calc
        poleResidual r * P w ≤ (4 * b / (z w) ^ 3) * poleResidual r := by
          rw [mul_comm (poleResidual r)]
          exact mul_le_mul_of_nonneg_right hUpper (pole_residual_nonneg hr)
        _ = 4 * ((b / (z w) ^ 3) * poleResidual r) := by ring
        _ ≤ 4 * (F w y - P w) := mul_le_mul_of_nonneg_left hLower (by norm_num)
    refine ⟨(div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 ?_, relative_distance hr hG⟩
    change poleResidual r ≤ e * 4
    simpa only [mul_comm e 4] using hG
  · intro r hr
    have hAtBot : Tendsto (fun w : ℝ => (-w) ^ ((4 : ℝ)⁻¹)) atBot atTop :=
      (tendsto_rpow_atTop (show 0 < (4 : ℝ)⁻¹ by norm_num)).comp tendsto_neg_atBot_atTop
    have hScaled := negative_optimizer_scale hA hD (w := id) (l := atBot)
      tendsto_id hzPos (fun w => (hz w).2.1)
    have hZ : Tendsto z atBot (𝓝 0) := by
      have h := hScaled.mul (tendsto_inv_atTop_zero.comp hAtBot)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with w hw
      change ((-w) ^ ((4 : ℝ)⁻¹) * z w) * ((-w) ^ ((4 : ℝ)⁻¹))⁻¹ = z w
      rw [mul_comm _ (z w), mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos (neg_pos.mpr hw) _).ne', mul_one]
    let correction (w : ℝ) := (A + D) * (z w) ^ 5 / b
    have hCorrection : Tendsto correction atBot (𝓝 0) := by
      simpa [correction, Pi.div_def] using ((hZ.pow 5).const_mul (A + D)).div_const b
    have hNum : Tendsto (fun w => poleResidual r + correction w * (r - 1) ^ 2)
        atBot (𝓝 (poleResidual r)) := by
      simpa only [zero_mul,add_zero] using
        (hCorrection.mul_const ((r - 1) ^ 2)).const_add (poleResidual r)
    have hDen : Tendsto (fun w => (4 : ℝ) - correction w) atBot (𝓝 4) := by
      simpa only [sub_zero] using hCorrection.const_sub 4
    refine (hNum.div hDen (by norm_num)).congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with w hw
    obtain ⟨hValue,hGap⟩ := negative_profile_exact hw (hzPos w) hr (hz w).2.1
    change F w (z w) = _ at hValue
    change F w (r * z w) - F w (z w) = _ at hGap
    rw [hMin] at hValue hGap
    change (poleResidual r + correction w * (r - 1) ^ 2) / (4 - correction w) =
      (F w (r * z w) - P w) / P w
    rw [hGap,hValue]
    have hDenPos : 0 < 4 - correction w := by
      have hc : (4 - correction w) * (b / (z w) ^ 3) = P w := by
        rw [hValue]
        unfold correction
        field_simp [(hzPos w).ne',hb.ne']
      exact pos_of_mul_pos_left (by rw [hc]; exact hP w)
        (div_nonneg hb.le (pow_nonneg (hzPos w).le 3))
    unfold correction
    field_simp [(hzPos w).ne',hb.ne']

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RelativeProfileStability
