/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Order.Monotone.Union]
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison.gap_strictAntiOn_from_three_quarters; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison.lowerRows_verified
   digest: The attained sharp quadratic gap coefficient strictly decreases on [3/4, 1]. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison
import Mathlib.Order.Monotone.Union

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FactoredSampling

private theorem radical_difference {t a b sa sb : ℝ}
    (ha : sa ^ 2 = 1 - t*a) (hb : sb ^ 2 = 1 - t*b) (h : sa + sb ≠ 0) :
    sb - sa = t*(a-b)/(sa+sb) := by
  apply (eq_div_iff h).2
  linear_combination hb - ha

private theorem normalizedCost_difference {t a b sa sb : ℝ}
    (ha : sa ^ 2 = 1 - t*a) (hb : sb ^ 2 = 1 - t*b)
    (h : sa + sb ≠ 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha1 : 1-a ≠ 0) (hb1 : 1-b ≠ 0) :
    (1+sb)/(b^2*(1-b)) - t/(4*b) - ((1+sa)/(a^2*(1-a)) - t/(4*a)) =
      (a-b)*((1+sa)*((a+b)-(a^2+a*b+b^2))/((a^2*(1-a))*(b^2*(1-b))) +
        t/((sa+sb)*(b^2*(1-b))) - t/(4*a*b)) := by
  have hrad := radical_difference ha hb h
  calc
    _ = (1+sa)*(1/(b^2*(1-b)) - 1/(a^2*(1-a))) +
        (sb-sa)/(b^2*(1-b)) + t/(4*a) - t/(4*b) := by
      field_simp [ha0, hb0, ha1, hb1]
      ring
    _ = _ := by
      rw [hrad]
      field_simp [h, ha0, hb0, ha1, hb1]
      ring

private theorem scalePartial_difference {t a b sa sb : ℝ}
    (ha : sa ^ 2 = 1 - t*a) (hb : sb ^ 2 = 1 - t*b) (h : sa + sb ≠ 0)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha1 : 1-a ≠ 0) (hb1 : 1-b ≠ 0)
    (hsa : sa ≠ 0) (hsb : sb ≠ 0) :
    (-1/(2*b*(1-b)*sb) - 1/(4*b)) - (-1/(2*a*(1-a)*sa) - 1/(4*a)) =
      (a-b)*((t*b*(1-b)/(sa+sb) + (a+b-1)*sa) /
        (2*(a*(1-a)*sa)*(b*(1-b)*sb)) - 1/(4*a*b)) := by
  have hdiff : b*(1-b)*sb - a*(1-a)*sa =
      (a-b)*(t*b*(1-b)/(sa+sb)+(a+b-1)*sa) := by
    calc
      _ = b*(1-b)*(sb-sa) + (a-b)*(a+b-1)*sa := by ring
      _ = _ := by
        rw [radical_difference ha hb h]
        ring
  calc
    _ = (b*(1-b)*sb-a*(1-a)*sa) / (2*(a*(1-a)*sa)*(b*(1-b)*sb)) +
        (1/(4*a)-1/(4*b)) := by
      field_simp [ha0, hb0, ha1, hb1, hsa, hsb]
      ring
    _ = _ := by
      rw [hdiff]
      field_simp [h, ha0, hb0, ha1, hb1, hsa, hsb]
      ring

end FactoredSampling

open Set

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
  (E Er Et Err Ert R Rr Rrr H F_radial F_scale F_radial_radial F_radial_scale normalizedCost_eq_profile)

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison
  (RationalBox ProfileExpr Cell values below above below_sound above_sound
    scale anchor ratio radical invDen logDerivative invDenDerivative radial curvature mixed positiveRad eval_radial eval_curvature
    eval_add eval_sub eval_mul eval_div eval_neg eval_pow eval_nat strictAntiOn_of_cell_signs)
open scoped D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison


namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingIntermediateGapComparison

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison.ProfileExpr
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison.RationalBox

private def invCostDen (r : ProfileExpr) := r^2*(1-r)

private def costDifference :=
  (1+radical anchor)*((anchor+ratio)-(anchor^2+anchor*ratio+ratio^2)) /
    (invCostDen anchor*invCostDen ratio) +
    scale/((radical anchor+radical ratio)*invCostDen ratio) - scale/(4*anchor*ratio)

private def scaleDen (r : ProfileExpr) := r*(1-r)*radical r

private def scaleDifference :=
  (scale*ratio*(1-ratio)/(radical anchor+radical ratio) +
    (anchor+ratio-1)*radical anchor)/(2*scaleDen anchor*scaleDen ratio) - 1/(4*anchor*ratio)

private def stationary :=
  (anchor-ratio)*(-radial ratio-2*costDifference)

private def slope :=
  curvature anchor*scaleDifference + 2*(64+8*(1-scale))*mixed anchor

structure Row where
  tLo : Nat
  tHi : Nat
  aLo : Nat
  aHi : Nat
  bLo : Nat
  bHi : Nat

private def endpoint (i : Nat) : ℚ := (i : ℚ)/102400

private def Row.scales (c : Row) : RationalBox := ⟨endpoint c.tLo, endpoint c.tHi⟩
private def Row.anchors (c : Row) : RationalBox := ⟨(c.aLo : ℚ)/10^6, (c.aHi : ℚ)/10^6⟩
private def Row.ratios (c : Row) : RationalBox := ⟨(c.bLo : ℚ)/10^4, (c.bHi : ℚ)/10^4⟩

private def minMargin : ℚ := 1/10^9

private def check (c : Row) : Bool :=
  let T := c.scales
  let A := c.anchors
  let B := c.ratios
  decide (0 ≤ T.lo ∧ T.hi ≤ 1 ∧ 0 < B.lo ∧ B.lo ≤ B.hi ∧
    B.hi < A.lo ∧ A.lo ≤ A.hi ∧ A.hi < 1) &&
  below T A (point A.lo) (radial ratio) (-minMargin) &&
  above T A (point A.hi) (radial ratio) minMargin &&
  above T A (point B.lo) stationary minMargin &&
  below T A (point B.hi) stationary (-minMargin) &&
  above T A B (curvature anchor) 1 &&
  below T A B (mixed anchor) (-1) &&
  below T A B slope (-1)

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingIntermediateGapComparison

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingIntermediateGapComparison

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison.ProfileExpr
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison.RationalBox

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (normalizedCost normalizedCost_strictConvex normalize_minimizer)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
  (quadraticGapQuotient scale_gap_quotient_unique scale_gap_quotient_minimizer_left)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
  (costPair costPair_smooth cost_differentiableAt gapStationaryEquation
    hasDerivAt_gap_of_off_diagonal costRadial_smooth implicit_branch_with_derivative)

private def Row.cell (c : Row) (floor : ℚ) : Cell :=
  ⟨⟨floor, c.scales.hi⟩, c.anchors, c.ratios⟩

private theorem valid_of_check {c : Row} (h : check c = true) {floor : ℚ}
    (hf : 0 < floor) : (c.cell floor).Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨hf, h.1.1.1.1.1.1.1.2⟩

attribute [local simp] eval_add eval_sub eval_mul eval_div eval_neg eval_pow eval_nat

private theorem eval_stationary {t a b : ℝ} (ht : t ≤ 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    eval (values t a b) stationary =
      deriv (normalizedCost t) b*(b-a) - 2*( normalizedCost t b-normalizedCost t a) := by
  have hA := positiveRad ht ha
  have hB := positiveRad ht hb
  have hsa := Real.sqrt_pos.2 hA
  have hsb := Real.sqrt_pos.2 hB
  have he := FactoredSampling.normalizedCost_difference (Real.sq_sqrt hA.le)
    (Real.sq_sqrt hB.le) (add_pos hsa hsb).ne' ha.1.ne' hb.1.ne'
    (sub_pos.mpr ha.2).ne' (sub_pos.mpr hb.2).ne'
  have hform (x : ℝ) : E t x (Real.sqrt (1-t*x)) =
      (1+Real.sqrt (1-t*x))/(x^2*(1-x))-t/(4*x) := by
    simp [E, R, div_eq_mul_inv]
  rw [normalizedCost_eq_profile t b, normalizedCost_eq_profile t a, hform b, hform a, he]
  simp only [stationary, eval_mul, eval_sub, eval_neg, eval_radial ht hb]
  simp [costDifference, ratio, anchor, scale, invCostDen, radical, values, ProfileExpr.eval]
  ring

private theorem eval_mixed {t a b : ℝ} (ht : t ≤ 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    eval (values t a b) (mixed anchor) = deriv (fun u => deriv (normalizedCost u) a) t := by
  rw [(F_radial_scale ha (positiveRad ht ha)).deriv]
  simp [mixed, anchor, scale, radical, invDenDerivative, invDen, logDerivative, values,
    ProfileExpr.eval, Ert, Rr, R, H]

private theorem eval_scaleDifference {t a b : ℝ} (ht : t ≤ 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) (hba : b < a) :
    eval (values t a b) scaleDifference =
      (deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t) /
        (a-b) := by
  have hA := positiveRad ht ha
  have hB := positiveRad ht hb
  have hsa := Real.sqrt_pos.2 hA
  have hsb := Real.sqrt_pos.2 hB
  have he := FactoredSampling.scalePartial_difference (Real.sq_sqrt hA.le)
    (Real.sq_sqrt hB.le) (add_pos hsa hsb).ne' ha.1.ne' hb.1.ne'
    (sub_pos.mpr ha.2).ne' (sub_pos.mpr hb.2).ne' hsa.ne' hsb.ne'
  rw [(F_scale hb hB).deriv, (F_scale ha hA).deriv]
  have hform (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (h : 0 < 1-t*x) :
      Et x (Real.sqrt (1-t*x)) = -1/(2*x*(1-x)*Real.sqrt (1-t*x)) - 1/(4*x) := by
    unfold Et R
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne', (Real.sqrt_pos.2 h).ne']
  rw [hform b hb hB, hform a ha hA, he]
  simp only [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hba.ne')]
  simp [scaleDifference, scaleDen, ratio, anchor, scale, radical, values, ProfileExpr.eval]

private theorem eval_slope {t a b : ℝ} (ht : t ≤ 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) (hba : b < a) :
    eval (values t a b) slope =
      deriv (deriv (normalizedCost t)) a *
        ((deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t) / (a-b))
        + 2*(64+8*(1-t))*deriv (fun u => deriv (normalizedCost u) a) t := by
  simp only [slope, eval_add, eval_sub, eval_mul, eval_curvature ht ha,
    eval_scaleDifference ht ha hb hba, eval_mixed ht ha]
  norm_num [ProfileExpr.eval, scale, values]

private theorem margin_pos : (0:ℝ) < (minMargin : ℝ) := by norm_num [minMargin]

private theorem radial_signs {c : Row} (hc : check c = true) {floor : ℚ} (hf : 0 < floor) {t : ℝ} (ht : c.scales.Holds t) :
    deriv (normalizedCost t) c.anchors.lo < 0 ∧ 0 < deriv (normalizedCost t) c.anchors.hi := by
  have hv := valid_of_check hc hf
  have hlo := (show c.anchors.Holds (c.anchors.lo : ℝ) from Cell.anchorLo_holds hv)
  have hhi := (show c.anchors.Holds (c.anchors.hi : ℝ) from Cell.anchorHi_holds hv)
  have ht' : t ≤ 1 := ht.2.trans (by exact_mod_cast hv.2.1)
  simp only [check, Bool.and_eq_true] at hc
  have hL := below_sound ht hlo (holds_point c.anchors.lo) hc.1.1.1.1.1.1.2
  have hH := above_sound ht hlo (holds_point c.anchors.hi) hc.1.1.1.1.1.2
  rw [eval_radial ht' (Cell.anchor_mem hv hlo)] at hL
  rw [eval_radial ht' (Cell.anchor_mem hv hhi)] at hH
  exact ⟨hL.trans_lt (by simpa only [Rat.cast_neg] using neg_neg_of_pos margin_pos),
    margin_pos.trans_le hH⟩

private theorem stationary_signs {c : Row} (hc : check c = true) {floor : ℚ} (hf : 0 < floor) {t a : ℝ} (ht : c.scales.Holds t)
    (ha : c.anchors.Holds a) :
    0 < deriv (normalizedCost t) c.ratios.lo * ((c.ratios.lo:ℝ)-a) -
      2 * (normalizedCost t c.ratios.lo-normalizedCost t a) ∧
    deriv (normalizedCost t) c.ratios.hi * ((c.ratios.hi:ℝ)-a) -
      2 * (normalizedCost t c.ratios.hi-normalizedCost t a) < 0 := by
  have hv := valid_of_check hc hf
  have ht' : t ≤ 1 := ht.2.trans (by exact_mod_cast hv.2.1)
  simp only [check, Bool.and_eq_true] at hc
  have hL := above_sound ht ha (holds_point c.ratios.lo) hc.1.1.1.1.2
  have hH := below_sound ht ha (holds_point c.ratios.hi) hc.1.1.1.2
  rw [eval_stationary ht' (Cell.anchor_mem hv ha) (Cell.ratio_mem hv (show c.ratios.Holds (c.ratios.lo : ℝ) from Cell.ratioLo_holds hv))] at hL
  rw [eval_stationary ht' (Cell.anchor_mem hv ha) (Cell.ratio_mem hv (show c.ratios.Holds (c.ratios.hi : ℝ) from Cell.ratioHi_holds hv))] at hH
  exact ⟨margin_pos.trans_le hL,
    hH.trans_lt (by simpa only [Rat.cast_neg] using neg_neg_of_pos margin_pos)⟩

private theorem reduced_slope_sign {c : Row} (hc : check c = true) {floor : ℚ} (hf : 0 < floor) {t a b : ℝ} (ht : c.scales.Holds t)
    (ha : c.anchors.Holds a) (hb : c.ratios.Holds b) :
    0 < deriv (deriv (normalizedCost t)) a ∧
    deriv (fun u => deriv (normalizedCost u) a) t < 0 ∧
    (deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t) /
        (a-b)^2 + 2*(64+8*(1-t)) *
          deriv (fun u => deriv (normalizedCost u) a) t /
            ((a-b) * deriv (deriv (normalizedCost t)) a) < 0 := by
  have hv := valid_of_check hc hf
  have ht' : t ≤ 1 := ht.2.trans (by exact_mod_cast hv.2.1)
  simp only [check, Bool.and_eq_true] at hc
  have hC := above_sound ht ha hb hc.1.1.2
  have hM := below_sound ht ha hb hc.1.2
  have hS := below_sound ht ha hb hc.2
  rw [eval_curvature ht' (Cell.anchor_mem hv ha)] at hC
  rw [eval_mixed ht' (Cell.anchor_mem hv ha)] at hM
  have hba := Cell.ratio_lt_anchor hv ha hb
  rw [eval_slope ht' (Cell.anchor_mem hv ha) (Cell.ratio_mem hv hb) hba] at hS
  have hCpos := (by norm_num : (0:ℝ) < ((1:ℚ):ℝ)).trans_le hC
  have hd := sub_pos.mpr hba
  refine ⟨hCpos, hM.trans_lt (by norm_num), ?_⟩
  let C := deriv (deriv (normalizedCost t)) a
  let S := deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t
  let M := deriv (fun u => deriv (normalizedCost u) a) t
  change C * (S/(a-b)) + 2*(64+8*(1-t))*M ≤ ((-1:ℚ):ℝ) at hS
  change S/(a-b)^2 + 2*(64+8*(1-t))*M/((a-b)*C) < 0
  have hEq : S/(a-b)^2 + 2*(64+8*(1-t))*M/((a-b)*C) =
      (C*(S/(a-b)) + 2*(64+8*(1-t))*M)/((a-b)*C) := by
    field_simp [hd.ne', show C ≠ 0 from hCpos.ne']
  rw [hEq]
  exact div_neg_of_neg_of_pos (hS.trans_lt (by norm_num)) (mul_pos hd hCpos)

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (three_design_scale_dependent_quadratic_gap samplingCost_normalize)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling (threeDesignCost)

private theorem normalized_gap_lower {t a b : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hm : IsMinOn (normalizedCost t) (Ioo 0 1) a) :
    (64+8*(1-t))*(a-b)^2 ≤ normalizedCost t b-normalizedCost t a := by
  obtain ⟨a₀,ha₀,hu,hgap⟩ := three_design_scale_dependent_quadratic_gap ht
  have ha₀' : a₀ ∈ Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ) < 2/3).trans ha₀.1,ha₀.2⟩
  have hm₀ := normalize_minimizer ht ha₀' ((hu (a₀,1)).mpr rfl).2
  have he := (normalizedCost_strictConvex ht).eq_of_isMinOn hm hm₀ ha ha₀'
  have hh := hgap b 1 hb.1 hb.2 le_rfl
  change threeDesignCost t a₀ 1 + (64+8*(1-t))*(8-2*t)*(b/1-a₀)^2 ≤
    1^3 * threeDesignCost t b 1 at hh
  rw [samplingCost_normalize ht ha₀', samplingCost_normalize ht hb, ← he] at hh
  simp only [div_one, one_pow, one_mul] at hh
  have hp : 0 < 8 - 2*t := by linarith [ht.2]
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith only [hh]

private theorem slope_sign {c : Row} (hc : check c = true) {floor : ℚ} (hf : 0 < floor) {t a b : ℝ} (ht : c.scales.Holds t)
    (ha : c.anchors.Holds a) (hb : c.ratios.Holds b)
    (htPos : 0 < t) (hm : IsMinOn (normalizedCost t) (Ioo 0 1) a) :
    0 < deriv (deriv (normalizedCost t)) a ∧
    (deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t) /
        (a-b)^2 + 2*(normalizedCost t b-normalizedCost t a) *
          deriv (fun u => deriv (normalizedCost u) a) t /
            ((a-b)^3 * deriv (deriv (normalizedCost t)) a) < 0 := by
  have hv := valid_of_check hc hf
  obtain ⟨hC,hM,hS⟩ := reduced_slope_sign hc hf ht ha hb
  have hgap := normalized_gap_lower ⟨htPos, ht.2.trans (by exact_mod_cast hv.2.1)⟩ (Cell.anchor_mem hv ha)
    (Cell.ratio_mem hv hb) hm
  let d := a-b
  let C := deriv (deriv (normalizedCost t)) a
  let M := deriv (fun u => deriv (normalizedCost u) a) t
  have hd : 0 < d := sub_pos.mpr (Cell.ratio_lt_anchor hv ha hb)
  have hmul : 2*(normalizedCost t b-normalizedCost t a)*M ≤
      2*((64+8*(1-t))*d^2)*M :=
    mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hgap (by norm_num)) hM.le
  have hden : 0 < d^3*C := mul_pos (pow_pos hd _) hC
  have hle := div_le_div_of_nonneg_right hmul hden.le
  have heq : 2*((64+8*(1-t))*d^2)*M/(d^3*C) =
      2*(64+8*(1-t))*M/(d*C) := by
    field_simp [hd.ne', hC.ne']
  rw [heq] at hle
  exact ⟨hC, (add_le_add_right hle _).trans_lt hS⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingIntermediateGapComparison

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingIntermediateGapComparison

open Set Filter
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison.RationalBox
open scoped Topology ContDiff

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (normalizedCost normalizedCost_strictConvex normalize_minimizer)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
  (quadraticGapQuotient scale_gap_quotient_unique scale_gap_quotient_minimizer_left)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
  (gapStationaryEquation)

private theorem local_anti {c : Row} (hc : check c = true) {a b : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0:ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t)) :
    StrictAntiOn (fun t => quadraticGapQuotient (normalizedCost t) (a t) (b t))
      (Icc (c.scales.lo : ℝ) c.scales.hi ∩ Ioi 0) := by
  intro x hx y hy hxy
  obtain ⟨q, hq0, hqx⟩ := exists_rat_btwn (show (0 : ℝ) < x from hx.2)
  let floor := max q c.scales.lo
  have hfloor : 0 < floor := (by exact_mod_cast hq0 : 0 < q).trans_le (le_max_left _ _)
  have hfloor_ge : c.scales.lo ≤ floor := le_max_right _ _
  have hfloor_le : (floor : ℝ) ≤ x := by
    dsimp [floor]
    exact_mod_cast (show max (q : ℝ) (c.scales.lo : ℝ) ≤ x from max_le hqx.le hx.1.1)
  have hv := valid_of_check hc hfloor
  have original {t : ℝ} (ht : (c.cell floor).scales.Holds t) : c.scales.Holds t := by
    exact ⟨(show (c.scales.lo : ℝ) ≤ floor by exact_mod_cast hfloor_ge).trans ht.1, ht.2⟩
  exact strictAntiOn_of_cell_signs hv
    (fun ht => radial_signs hc hfloor (original ht))
    (fun ht ha' => stationary_signs hc hfloor (original ht) ha')
    (fun ht ha' hb' hm => slope_sign hc hfloor (original ht) ha' hb' (Cell.scale_mem hv ht).1 hm) ha hb
      ⟨hfloor_le, hx.1.2⟩ ⟨hfloor_le.trans hxy.le, hy.1.2⟩ hxy

def chainCheck (last : Nat) : Nat → List Row → Bool
  | start, [] => decide (start = last)
  | start, c :: rest =>
    decide (start = c.tLo ∧ c.tLo < c.tHi) && check c && chainCheck last c.tHi rest

private theorem real_endpoint_mono : Monotone (fun i => (endpoint i : ℝ)) := by
  intro i j h
  simp only [endpoint, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem chain_sound {f : ℝ → ℝ} {last : Nat} (cells : List Row)
    (hcell : ∀ c : Row, check c = true → StrictAntiOn f
      (Icc (c.scales.lo : ℝ) c.scales.hi ∩ Ioi 0))
    {start : Nat} (hc : chainCheck last start cells = true) :
    start ≤ last ∧ StrictAntiOn f (Icc (endpoint start : ℝ) (endpoint last : ℝ) ∩ Ioi 0) := by
  induction cells generalizing start with
  | nil =>
    have h : start = last := by simpa [chainCheck] using hc
    subst start
    refine ⟨le_rfl, ?_⟩
    intro x hx y hy hlt
    exact False.elim ((not_lt_of_ge (hy.1.2.trans hx.1.1)) hlt)
  | cons c rest ih =>
    have h := hc
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h₀⟩, hC⟩, hR⟩ := h
    obtain ⟨h₁, hAnti⟩ := ih hR
    have h₀' := real_endpoint_mono h₀.le
    have h₁' := real_endpoint_mono h₁
    refine ⟨h₀.le.trans h₁, ?_⟩
    have hpositive : (0 : ℝ) < (endpoint c.tHi : ℝ) := by
      simp only [endpoint, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
      exact div_pos (by exact_mod_cast (Nat.zero_lt_of_lt h₀)) (by norm_num)
    rw [← Icc_union_Icc_eq_Icc h₀' h₁', union_inter_distrib_right]
    exact (hcell c hC).union hAnti
      ⟨⟨⟨h₀',le_rfl⟩,hpositive⟩,fun _ hx => hx.1.2⟩
      ⟨⟨⟨le_rfl,h₁'⟩,hpositive⟩,fun _ hx => hx.1.1⟩

theorem chain_append {a b c : Nat} {xs ys : List Row}
    (hx : chainCheck b a xs = true) (hy : chainCheck c b ys = true) :
    chainCheck c a (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
    have he : a = b := by simpa [chainCheck] using hx
    simpa [he] using hy
  | cons row rows ih =>
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq, List.cons_append] at hx ⊢
    exact ⟨hx.1,ih hx.2⟩

/-- A chain of certified rational cells compares the actual minimizing quotients at positive scales. -/
theorem chain_comparison {a b : ℝ → ℝ} {start last : Nat} {cells : List Row}
    (hc : chainCheck last start cells = true)
    (ha : ∀ t ∈ Ioc (0:ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t)) :
    StrictAntiOn (fun t => quadraticGapQuotient (normalizedCost t) (a t) (b t))
      (Icc ((start : ℝ)/102400) ((last : ℝ)/102400) ∩ Ioi 0) := by
  have h := (chain_sound cells (fun _ hc' => local_anti hc' ha hb) hc).2
  simpa only [endpoint, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h

private def batchLower0 : List Row := [
  ⟨76800, 77040, 686938, 687070, 5729, 5930⟩,
  ⟨77040, 77280, 687053, 687185, 5729, 5930⟩,
  ⟨77280, 77520, 687169, 687301, 5730, 5931⟩,
  ⟨77520, 77760, 687285, 687418, 5730, 5931⟩,
  ⟨77760, 78000, 687402, 687536, 5730, 5931⟩,
  ⟨78000, 78240, 687519, 687654, 5731, 5932⟩,
  ⟨78240, 78480, 687637, 687773, 5731, 5932⟩,
  ⟨78480, 78720, 687756, 687892, 5731, 5932⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verifiedLower0 : chainCheck 78720 76800 batchLower0 = true := by decide +kernel

private def batchLower1 : List Row := [
  ⟨78720, 78960, 687876, 688012, 5732, 5933⟩,
  ⟨78960, 79200, 687996, 688133, 5732, 5933⟩,
  ⟨79200, 79440, 688117, 688255, 5732, 5933⟩,
  ⟨79440, 79680, 688238, 688377, 5732, 5933⟩,
  ⟨79680, 79920, 688360, 688500, 5733, 5934⟩,
  ⟨79920, 80160, 688483, 688623, 5733, 5934⟩,
  ⟨80160, 80400, 688607, 688748, 5734, 5935⟩,
  ⟨80400, 80640, 688731, 688873, 5734, 5935⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verifiedLower1 : chainCheck 80640 78720 batchLower1 = true := by decide +kernel

private def batchLower2 : List Row := [
  ⟨80640, 80880, 688856, 688999, 5734, 5935⟩,
  ⟨80880, 81120, 688982, 689125, 5735, 5936⟩,
  ⟨81120, 81360, 689109, 689253, 5735, 5936⟩,
  ⟨81360, 81600, 689236, 689381, 5735, 5936⟩,
  ⟨81600, 81840, 689364, 689509, 5736, 5937⟩,
  ⟨81840, 82080, 689493, 689639, 5736, 5937⟩,
  ⟨82080, 82320, 689622, 689769, 5736, 5937⟩,
  ⟨82320, 82560, 689753, 689900, 5737, 5938⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verifiedLower2 : chainCheck 82560 80640 batchLower2 = true := by decide +kernel

private def batchLower3 : List Row := [
  ⟨82560, 82800, 689884, 690032, 5737, 5938⟩,
  ⟨82800, 83040, 690016, 690165, 5738, 5939⟩,
  ⟨83040, 83280, 690149, 690299, 5713, 5964⟩,
  ⟨83280, 83520, 690282, 690433, 5713, 5964⟩,
  ⟨83520, 83760, 690416, 690568, 5714, 5965⟩,
  ⟨83760, 84000, 690552, 690704, 5714, 5965⟩,
  ⟨84000, 84240, 690688, 690841, 5714, 5965⟩,
  ⟨84240, 84480, 690825, 690979, 5715, 5966⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verifiedLower3 : chainCheck 84480 82560 batchLower3 = true := by decide +kernel

private def batchLower4 : List Row := [
  ⟨84480, 84720, 690962, 691118, 5715, 5966⟩,
  ⟨84720, 84960, 691101, 691257, 5716, 5967⟩,
  ⟨84960, 85200, 691240, 691397, 5716, 5967⟩,
  ⟨85200, 85440, 691381, 691539, 5717, 5968⟩,
  ⟨85440, 85680, 691522, 691681, 5717, 5968⟩,
  ⟨85680, 85920, 691664, 691824, 5717, 5968⟩,
  ⟨85920, 86160, 691807, 691968, 5718, 5969⟩,
  ⟨86160, 86400, 691951, 692113, 5718, 5969⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verifiedLower4 : chainCheck 86400 84480 batchLower4 = true := by decide +kernel

private def batchLower5 : List Row := [
  ⟨86400, 86640, 692096, 692259, 5719, 5970⟩,
  ⟨86640, 86880, 692242, 692406, 5719, 5970⟩,
  ⟨86880, 87120, 692389, 692554, 5720, 5971⟩,
  ⟨87120, 87360, 692537, 692703, 5720, 5971⟩,
  ⟨87360, 87600, 692686, 692852, 5721, 5972⟩,
  ⟨87600, 87840, 692836, 693003, 5721, 5972⟩,
  ⟨87840, 88080, 692987, 693155, 5722, 5973⟩,
  ⟨88080, 88320, 693139, 693308, 5722, 5973⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verifiedLower5 : chainCheck 88320 86400 batchLower5 = true := by decide +kernel

private def batchLower6 : List Row := [
  ⟨88320, 88560, 693292, 693462, 5723, 5974⟩,
  ⟨88560, 88800, 693445, 693617, 5723, 5974⟩,
  ⟨88800, 89040, 693600, 693773, 5724, 5975⟩,
  ⟨89040, 89280, 693757, 693930, 5724, 5975⟩,
  ⟨89280, 89520, 693914, 694089, 5725, 5976⟩,
  ⟨89520, 89760, 694072, 694248, 5725, 5976⟩,
  ⟨89760, 90000, 694231, 694409, 5726, 5977⟩,
  ⟨90000, 90240, 694392, 694570, 5726, 5977⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verifiedLower6 : chainCheck 90240 88320 batchLower6 = true := by decide +kernel

private def batchLower7 : List Row := [
  ⟨90240, 90480, 694554, 694733, 5727, 5978⟩,
  ⟨90480, 90720, 694716, 694897, 5728, 5979⟩,
  ⟨90720, 90960, 694880, 695062, 5728, 5979⟩,
  ⟨90960, 91200, 695046, 695229, 5729, 5980⟩,
  ⟨91200, 91440, 695212, 695396, 5729, 5980⟩,
  ⟨91440, 91680, 695380, 695565, 5730, 5981⟩,
  ⟨91680, 91920, 695549, 695735, 5730, 5981⟩,
  ⟨91920, 92160, 695719, 695907, 5731, 5982⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verifiedLower7 : chainCheck 92160 90240 batchLower7 = true := by decide +kernel

private def lowerRows : List Row := batchLower0 ++ batchLower1 ++ batchLower2 ++ batchLower3 ++ batchLower4 ++ batchLower5 ++ batchLower6 ++ batchLower7
private theorem lowerRows_verified : chainCheck 92160 76800 lowerRows = true := by
  unfold lowerRows
  exact (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append verifiedLower0 verifiedLower1) verifiedLower2) verifiedLower3) verifiedLower4) verifiedLower5) verifiedLower6) verifiedLower7)

private def batch0 : List Row := [
  ⟨92160, 92304, 695893, 696007, 5777, 5938⟩,
  ⟨92304, 92448, 695997, 696111, 5777, 5938⟩,
  ⟨92448, 92592, 696100, 696215, 5777, 5938⟩,
  ⟨92592, 92736, 696205, 696320, 5778, 5939⟩,
  ⟨92736, 92880, 696310, 696425, 5778, 5939⟩,
  ⟨92880, 93024, 696415, 696531, 5779, 5940⟩,
  ⟨93024, 93168, 696521, 696638, 5779, 5940⟩,
  ⟨93168, 93312, 696627, 696744, 5779, 5940⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified0 : chainCheck 93312 92160 batch0 = true := by decide +kernel

private def batch1 : List Row := [
  ⟨93312, 93456, 696734, 696852, 5780, 5941⟩,
  ⟨93456, 93600, 696841, 696959, 5780, 5941⟩,
  ⟨93600, 93744, 696949, 697068, 5781, 5942⟩,
  ⟨93744, 93888, 697057, 697177, 5781, 5942⟩,
  ⟨93888, 94032, 697166, 697286, 5781, 5942⟩,
  ⟨94032, 94176, 697275, 697396, 5782, 5943⟩,
  ⟨94176, 94320, 697385, 697506, 5782, 5943⟩,
  ⟨94320, 94464, 697496, 697617, 5783, 5944⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified1 : chainCheck 94464 93312 batch1 = true := by decide +kernel

private def batch2 : List Row := [
  ⟨94464, 94608, 697606, 697728, 5783, 5944⟩,
  ⟨94608, 94752, 697718, 697840, 5784, 5945⟩,
  ⟨94752, 94896, 697830, 697953, 5784, 5945⟩,
  ⟨94896, 95040, 697942, 698066, 5785, 5946⟩,
  ⟨95040, 95184, 698055, 698179, 5785, 5946⟩,
  ⟨95184, 95328, 698169, 698293, 5786, 5947⟩,
  ⟨95328, 95472, 698283, 698408, 5786, 5947⟩,
  ⟨95472, 95616, 698398, 698523, 5786, 5947⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified2 : chainCheck 95616 94464 batch2 = true := by decide +kernel

private def batch3 : List Row := [
  ⟨95616, 95760, 698513, 698639, 5787, 5948⟩,
  ⟨95760, 95904, 698629, 698756, 5787, 5948⟩,
  ⟨95904, 96048, 698745, 698873, 5788, 5949⟩,
  ⟨96048, 96192, 698862, 698990, 5788, 5949⟩,
  ⟨96192, 96336, 698980, 699108, 5789, 5950⟩,
  ⟨96336, 96480, 699098, 699227, 5789, 5950⟩,
  ⟨96480, 96624, 699217, 699346, 5790, 5951⟩,
  ⟨96624, 96768, 699336, 699466, 5790, 5951⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified3 : chainCheck 96768 95616 batch3 = true := by decide +kernel

private def batch4 : List Row := [
  ⟨96768, 96912, 699456, 699587, 5791, 5952⟩,
  ⟨96912, 97056, 699577, 699708, 5792, 5953⟩,
  ⟨97056, 97200, 699698, 699830, 5792, 5953⟩,
  ⟨97200, 97344, 699820, 699952, 5793, 5954⟩,
  ⟨97344, 97488, 699942, 700076, 5793, 5954⟩,
  ⟨97488, 97632, 700065, 700199, 5794, 5955⟩,
  ⟨97632, 97776, 700189, 700324, 5794, 5955⟩,
  ⟨97776, 97920, 700313, 700449, 5795, 5956⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified4 : chainCheck 97920 96768 batch4 = true := by decide +kernel

private def batch5 : List Row := [
  ⟨97920, 98064, 700438, 700574, 5795, 5956⟩,
  ⟨98064, 98208, 700564, 700701, 5796, 5957⟩,
  ⟨98208, 98352, 700690, 700828, 5797, 5958⟩,
  ⟨98352, 98496, 700817, 700956, 5797, 5958⟩,
  ⟨98496, 98640, 700945, 701084, 5798, 5959⟩,
  ⟨98640, 98784, 701073, 701213, 5798, 5959⟩,
  ⟨98784, 98928, 701203, 701343, 5799, 5960⟩,
  ⟨98928, 99072, 701332, 701473, 5800, 5961⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified5 : chainCheck 99072 97920 batch5 = true := by decide +kernel

private def batch6 : List Row := [
  ⟨99072, 99216, 701463, 701605, 5800, 5961⟩,
  ⟨99216, 99360, 701594, 701737, 5801, 5962⟩,
  ⟨99360, 99504, 701726, 701869, 5802, 5963⟩,
  ⟨99504, 99648, 701859, 702003, 5802, 5963⟩,
  ⟨99648, 99792, 701992, 702137, 5803, 5964⟩,
  ⟨99792, 99936, 702126, 702272, 5804, 5965⟩,
  ⟨99936, 100080, 702261, 702408, 5804, 5965⟩,
  ⟨100080, 100224, 702397, 702544, 5805, 5966⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified6 : chainCheck 100224 99072 batch6 = true := by decide +kernel

private def batch7 : List Row := [
  ⟨100224, 100368, 702534, 702681, 5806, 5967⟩,
  ⟨100368, 100512, 702671, 702819, 5806, 5967⟩,
  ⟨100512, 100656, 702809, 702958, 5807, 5968⟩,
  ⟨100656, 100800, 702948, 703098, 5808, 5969⟩,
  ⟨100800, 100944, 703087, 703238, 5809, 5970⟩,
  ⟨100944, 101088, 703228, 703380, 5809, 5970⟩,
  ⟨101088, 101232, 703369, 703522, 5810, 5971⟩,
  ⟨101232, 101376, 703511, 703665, 5811, 5972⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified7 : chainCheck 101376 100224 batch7 = true := by decide +kernel

private def middleRows : List Row := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7
private theorem middleRows_verified : chainCheck 101376 92160 middleRows = true := by
  unfold middleRows
  exact (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append verified0 verified1) verified2) verified3) verified4) verified5) verified6) verified7)

private theorem intermediate_gap_antitone {a b : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0:ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t)) :
    StrictAntiOn (fun t => quadraticGapQuotient (normalizedCost t) (a t) (b t))
      (Icc (3/4 : ℝ) (99/100)) := by
  have h := (chain_sound (lowerRows ++ middleRows) (fun _ hc => local_anti hc ha hb)
    (chain_append lowerRows_verified middleRows_verified)).2
  have hl : (endpoint 76800 : ℝ) = 3/4 := by norm_num [endpoint]
  have hh : (endpoint 101376 : ℝ) = 99/100 := by norm_num [endpoint]
  rw [hl, hh] at h
  exact h.mono (fun x hx => ⟨hx, (by norm_num : (0:ℝ)<3/4).trans_le hx.1⟩)


/-- The attained sharp normalized gap coefficient strictly decreases on `[3/4, 1]`. -/
theorem gap_strictAntiOn_from_three_quarters :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      StrictAntiOn (fun t => quadraticGapQuotient (profile t) (a t) (b t))
        (Icc (3/4 : ℝ) 1) := by
  dsimp only
  intro a b ha hb
  rw [← Icc_union_Icc_eq_Icc (by norm_num : (3/4 : ℝ) ≤ 99/100)
    (by norm_num : (99/100 : ℝ) ≤ 1)]
  exact (intermediate_gap_antitone ha hb).union
    (AnchoredSamplingWideGapComparison.gap_strictAntiOn_near_one a b ha hb)
    ⟨⟨by norm_num, le_rfl⟩, fun _ hx => hx.2⟩
    ⟨⟨le_rfl, by norm_num⟩, fun _ hx => hx.1⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingIntermediateGapComparison
