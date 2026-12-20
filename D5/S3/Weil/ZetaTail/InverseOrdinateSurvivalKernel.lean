/- GID: D5/S3/Weil/ZetaTail/InverseOrdinateSurvivalKernel
   generality: G
   mirror-B: D5/B/S3/Weil/ZetaTail/InverseOrdinateSurvivalKernel
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: The scaled first-transition survival kernel has a uniform quadratic approximation in inverse-ordinate coordinates. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The first-transition survival kernel in inverse-ordinate coordinates -/

namespace D5.S3.Weil.ZetaTail.InverseOrdinateSurvivalKernel

noncomputable section

/-- Sector time at inverse-ordinate coordinate x and rescaling parameter G. -/
def sectorTime (a B G x : ℝ) : ℝ := a * Real.sqrt (1 + B^2 * x^2 / G^2)

/-- Uniform quadratic approximation over a compact inverse-ordinate window and all thresholds. -/
theorem scaled_survivalKernel_sub_quadratic_bound {A a B G x y : ℝ} (ha : 0 < a) (hG : 1 ≤ G)
    (hx : 0 ≤ x) (hxA : x ≤ A) (hy : 0 ≤ y) :
    |G^2 * max (1 - sectorTime a B G y / sectorTime a B G x) 0 -
        B^2 / 2 * max (x^2 - y^2) 0| ≤ B^4 * A^4 / (2 * G^2) := by
  have hG0 : 0 < G := zero_lt_one.trans_le hG
  let r (s : ℝ) := Real.sqrt (1 + B^2 * s^2 / G^2)
  have r_sq (s : ℝ) : r s ^ 2 = 1 + B^2 * s^2 / G^2 := by
    exact Real.sq_sqrt (by positivity)
  have r_ge_one (s : ℝ) : 1 ≤ r s := by
    dsimp [r]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (show (1 : ℝ) ≤ 1 + B^2 * s^2 / G^2 from le_add_of_nonneg_right (by positivity))
  have r_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : r s ≤ r t := by
    suffices s^2 ≤ t^2 by
      apply Real.sqrt_le_sqrt
      exact add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (sq_nonneg _)) (sq_nonneg _)) 1
    exact (sq_le_sq₀ hs (hs.trans hst)).mpr hst
  have rx : 0 < r x := zero_lt_one.trans_le (r_ge_one _)
  have ry : 0 < r y := zero_lt_one.trans_le (r_ge_one _)
  have ratio : sectorTime a B G y / sectorTime a B G x = r y / r x := by
    change (a * r y) / (a * r x) = _
    field_simp [ha.ne', rx.ne']
  rw [ratio]
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right (sub_nonpos.mpr ((one_le_div rx).mpr (r_mono hx hxy))),
        max_eq_right (sub_nonpos.mpr ((sq_le_sq₀ hx hy).mpr hxy))]
    simpa only [mul_zero, sub_zero, abs_zero] using
      (show 0 ≤ B^4 * A^4 / (2 * G^2) by positivity)
  have hsq : y^2 ≤ x^2 := (sq_le_sq₀ hy hx).mpr hyx
  have rle := r_mono hy hyx
  rw [max_eq_left (sub_nonneg.mpr ((div_le_one rx).mpr rle)),
    max_eq_left (sub_nonneg.mpr hsq)]
  let D := r x * (r x + r y)
  have hsum : 0 < r x + r y := add_pos rx ry
  have hD : 2 ≤ D := by
    change 2 ≤ r x * (r x + r y)
    have hs : 2 ≤ r x + r y := by linarith [r_ge_one x, r_ge_one y]
    calc
      2 ≤ 1 * (r x + r y) := by simpa using hs
      _ ≤ _ := mul_le_mul_of_nonneg_right (r_ge_one _) hsum.le
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have hDupper : D ≤ 2 * (1 + B^2 * x^2 / G^2) := by
    change r x * (r x + r y) ≤ _
    calc
      _ ≤ r x * (r x + r x) := mul_le_mul_of_nonneg_left (add_le_add_right rle _) rx.le
      _ = 2 * (r x)^2 := by ring
      _ = _ := by rw [r_sq]
  have hdiff : (r x-r y) * (r x+r y) = B^2 * (x^2-y^2) / G^2 := by
    calc
      _ = r x^2 - r y^2 := by ring
      _ = _ := by rw [r_sq, r_sq]; ring
  have hid : G^2 * (1 - r y / r x) = B^2 * (x^2-y^2) / D := by
    change G^2 * (1 - r y / r x) = B^2 * (x^2-y^2) / (r x * (r x+r y))
    field_simp [rx.ne', hsum.ne']
    have hh := congrArg (G^2 * ·) hdiff
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hG0.ne')] at hh
    linear_combination hh
  rw [hid]
  have hc : 0 ≤ B^2 * (x^2-y^2) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hsq)
  have hweight : 0 ≤ 1/2 - 1/D := by
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by norm_num) hD
  have hweightUpper : 1/2 - 1/D ≤ (B^2*x^2/G^2)/2 := by
    have hU : D-2 ≤ 2 * (B^2*x^2/G^2) := by linarith
    have hU0 : 0 ≤ 2 * (B^2*x^2/G^2) := by positivity
    calc
      _ = (D-2)/(2*D) := by field_simp [hD0.ne']
      _ ≤ (2 * (B^2*x^2/G^2))/(2*D) := div_le_div_of_nonneg_right hU (by positivity)
      _ ≤ (2 * (B^2*x^2/G^2))/4 := by
        apply div_le_div_of_nonneg_left hU0 (by norm_num)
        linarith
      _ = _ := by ring
  have hfinal :
      B^2 * (x^2-y^2) * ((B^2*x^2/G^2)/2) ≤ B^4 * A^4 / (2 * G^2) := by
    have hxAsq : x^2 ≤ A^2 := (sq_le_sq₀ hx (hx.trans hxA)).mpr hxA
    have hdiffA : x^2-y^2 ≤ A^2 := (sub_le_self _ (sq_nonneg _)).trans hxAsq
    have hfirst : B^2*(x^2-y^2) ≤ B^2*A^2 :=
      mul_le_mul_of_nonneg_left hdiffA (sq_nonneg _)
    have hsecond : (B^2*x^2/G^2)/2 ≤ (B^2*A^2/G^2)/2 :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxAsq (sq_nonneg _)) (sq_nonneg _))
        (by norm_num)
    calc
      _ ≤ (B^2*A^2) * ((B^2*A^2/G^2)/2) :=
        mul_le_mul hfirst hsecond (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ = B^2 * (x^2-y^2) * (1/2 - 1/D) := by
      have heq :
          B^2*(x^2-y^2)/D - B^2/2*(x^2-y^2) =
            -(B^2*(x^2-y^2)*(1/2-1/D)) := by ring
      rw [heq, abs_neg, abs_of_nonneg (mul_nonneg hc hweight)]
    _ ≤ B^2 * (x^2-y^2) * ((B^2*x^2/G^2)/2) := mul_le_mul_of_nonneg_left hweightUpper hc
    _ ≤ _ := hfinal


end

end D5.S3.Weil.ZetaTail.InverseOrdinateSurvivalKernel
