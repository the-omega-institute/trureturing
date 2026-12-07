/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Order.Monotone.Union]
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison.gap_strictAntiOn_from_three_quarters; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison.lowerRows_verified
   digest: The attained sharp quadratic gap coefficient strictly decreases on [3/4, 1]. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison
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

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison
  (minimizer_bracket_of_test_derivatives)

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison (RationalBox ProfileExpr values below above below_sound above_sound)


namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingIntermediateGapComparison

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison.ProfileExpr
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison.RationalBox

local instance (n : Nat) : OfNat ProfileExpr n := ⟨.rat n⟩
local instance : Add ProfileExpr := ⟨.add⟩
local instance : Sub ProfileExpr := ⟨.sub⟩
local instance : Mul ProfileExpr := ⟨.mul⟩
local instance : Div ProfileExpr := ⟨.div⟩
local instance : Neg ProfileExpr := ⟨.neg⟩
local instance : HPow ProfileExpr Nat ProfileExpr := ⟨.pow⟩

private def scale : ProfileExpr := .var 0
private def anchor : ProfileExpr := .var 1
private def ratio : ProfileExpr := .var 2

private def radical (r : ProfileExpr) := ProfileExpr.sqrt (1-scale*r)
private def invDen (r : ProfileExpr) := 1/(r^2*(1-r))
private def logDerivative (r : ProfileExpr) := 1/(1-r)-2/r
private def invDenDerivative (r : ProfileExpr) := invDen r * logDerivative r

private def radial (r : ProfileExpr) :=
  (1+radical r)*invDenDerivative r-scale*invDen r/(2*radical r)+scale/(4*r^2)

private def curvature (r : ProfileExpr) :=
  (1+radical r)*(invDen r*((logDerivative r)^2+1/(1-r)^2+2/r^2)) -
    scale*invDenDerivative r/(radical r) - scale^2*invDen r/(4*(radical r)^3) - scale/(2*r^3)

private def mixed (r : ProfileExpr) :=
  -(invDen r+r*invDenDerivative r)/(2*radical r) -
    scale*r*invDen r/(4*(radical r)^3) + 1/(4*r^2)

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

private structure Row where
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
  decide (0 < T.lo ∧ T.hi ≤ 1 ∧ 0 < B.lo ∧ B.lo ≤ B.hi ∧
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

private def Row.Valid (c : Row) : Prop :=
  let T := c.scales
  let A := c.anchors
  let B := c.ratios
  0 < T.lo ∧ T.hi ≤ 1 ∧ 0 < B.lo ∧ B.lo ≤ B.hi ∧
    B.hi < A.lo ∧ A.lo ≤ A.hi ∧ A.hi < 1

private theorem valid_of_check {c : Row} (h : check c = true) : c.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1

private theorem positiveRad {t r : ℝ} (ht : t ≤ 1) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < 1-t*r := by
  have h := mul_le_mul_of_nonneg_right ht hr.1.le
  linarith [hr.2]

private theorem Row.scale_mem {c : Row} (hc : c.Valid) {t : ℝ} (ht : c.scales.Holds t) :
    t ∈ Ioc (0:ℝ) 1 :=
  ⟨(show (0:ℝ) < c.scales.lo by exact_mod_cast hc.1).trans_le ht.1,
    ht.2.trans (by exact_mod_cast hc.2.1)⟩

private theorem Row.ratio_mem {c : Row} (hc : c.Valid) {b : ℝ} (hb : c.ratios.Holds b) :
    b ∈ Ioo (0:ℝ) 1 := by
  have h₁ : (0:ℝ) < c.ratios.lo := by exact_mod_cast hc.2.2.1
  have h₂ : (c.ratios.hi:ℝ) < c.anchors.lo := by exact_mod_cast hc.2.2.2.2.1
  have h₃ : (c.anchors.lo:ℝ) ≤ c.anchors.hi := by exact_mod_cast hc.2.2.2.2.2.1
  have h₄ : (c.anchors.hi:ℝ) < 1 := by exact_mod_cast hc.2.2.2.2.2.2
  exact ⟨h₁.trans_le hb.1, hb.2.trans_lt (h₂.trans (h₃.trans_lt h₄))⟩

private theorem Row.anchor_mem {c : Row} (hc : c.Valid) {a : ℝ} (ha : c.anchors.Holds a) :
    a ∈ Ioo (0:ℝ) 1 := by
  have h₁ : (0:ℝ) < c.ratios.lo := by exact_mod_cast hc.2.2.1
  have h₂ : (c.ratios.lo:ℝ) ≤ c.ratios.hi := by exact_mod_cast hc.2.2.2.1
  have h₃ : (c.ratios.hi:ℝ) < c.anchors.lo := by exact_mod_cast hc.2.2.2.2.1
  have h₄ : (c.anchors.hi:ℝ) < 1 := by exact_mod_cast hc.2.2.2.2.2.2
  exact ⟨h₁.trans_le (h₂.trans (h₃.le.trans ha.1)), ha.2.trans_lt h₄⟩

private theorem Row.ratio_lt_anchor {c : Row} (hc : c.Valid) {a b : ℝ}
    (ha : c.anchors.Holds a) (hb : c.ratios.Holds b) : b < a :=
  hb.2.trans_lt ((show (c.ratios.hi:ℝ) < c.anchors.lo by exact_mod_cast hc.2.2.2.2.1).trans_le ha.1)

private theorem Row.anchorLo_holds {c : Row} (hc : c.Valid) : c.anchors.Holds c.anchors.lo :=
  ⟨le_rfl, by exact_mod_cast hc.2.2.2.2.2.1⟩
private theorem Row.anchorHi_holds {c : Row} (hc : c.Valid) : c.anchors.Holds c.anchors.hi :=
  ⟨by exact_mod_cast hc.2.2.2.2.2.1, le_rfl⟩
private theorem Row.ratioLo_holds {c : Row} (hc : c.Valid) : c.ratios.Holds c.ratios.lo :=
  ⟨le_rfl, by exact_mod_cast hc.2.2.2.1⟩
private theorem Row.ratioHi_holds {c : Row} (hc : c.Valid) : c.ratios.Holds c.ratios.hi :=
  ⟨by exact_mod_cast hc.2.2.2.1, le_rfl⟩

local instance (n : Nat) : OfNat ProfileExpr n := ⟨.rat n⟩
local instance : Add ProfileExpr := ⟨.add⟩
local instance : Sub ProfileExpr := ⟨.sub⟩
local instance : Mul ProfileExpr := ⟨.mul⟩
local instance : Div ProfileExpr := ⟨.div⟩
local instance : Neg ProfileExpr := ⟨.neg⟩
local instance : HPow ProfileExpr Nat ProfileExpr := ⟨.pow⟩

private theorem eval_add (v) (a b : ProfileExpr) : eval v (a+b) = eval v a+eval v b := rfl
private theorem eval_sub (v) (a b : ProfileExpr) : eval v (a-b) = eval v a-eval v b := rfl
private theorem eval_mul (v) (a b : ProfileExpr) : eval v (a*b) = eval v a*eval v b := rfl
private theorem eval_div (v) (a b : ProfileExpr) : eval v (a/b) = eval v a/eval v b := rfl
private theorem eval_neg (v) (a : ProfileExpr) : eval v (-a) = -eval v a := rfl
private theorem eval_pow (v) (a : ProfileExpr) (n : ℕ) : eval v (a^n) = eval v a^n := rfl
private theorem eval_nat (v) (n : Nat) :
    eval v (@OfNat.ofNat ProfileExpr n _) = (n:ℝ) := by
  change ((n:ℚ):ℝ) = _
  exact Rat.cast_natCast n

attribute [local simp] eval_add eval_sub eval_mul eval_div eval_neg eval_pow eval_nat

private theorem eval_radial {t a b : ℝ} (ht : t ≤ 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    eval (values t a b) (radial ratio) = deriv (normalizedCost t) b := by
  rw [(F_radial hb (positiveRad ht hb)).deriv]
  simp [radial, ratio, scale, radical, invDenDerivative, invDen, logDerivative, values,
    ProfileExpr.eval, Er, Rr, R, H]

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

private theorem eval_curvature {t a b : ℝ} (ht : t ≤ 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    eval (values t a b) (curvature anchor) = deriv (deriv (normalizedCost t)) a := by
  rw [(F_radial_radial ha (positiveRad ht ha)).deriv]
  simp [curvature, anchor, scale, radical, invDenDerivative, invDen, logDerivative, values,
    ProfileExpr.eval, Err, Rrr, Rr, R, H]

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

private theorem radial_signs {c : Row} (hc : check c = true) {t : ℝ} (ht : c.scales.Holds t) :
    deriv (normalizedCost t) c.anchors.lo < 0 ∧ 0 < deriv (normalizedCost t) c.anchors.hi := by
  have hv := valid_of_check hc
  have hlo := (Row.anchorLo_holds hv)
  have hhi := (Row.anchorHi_holds hv)
  have ht' := (Row.scale_mem hv ht).2
  simp only [check, Bool.and_eq_true] at hc
  have hL := below_sound ht hlo (holds_point c.anchors.lo) hc.1.1.1.1.1.1.2
  have hH := above_sound ht hlo (holds_point c.anchors.hi) hc.1.1.1.1.1.2
  rw [eval_radial ht' (Row.anchor_mem hv hlo)] at hL
  rw [eval_radial ht' (Row.anchor_mem hv hhi)] at hH
  exact ⟨hL.trans_lt (by simpa only [Rat.cast_neg] using neg_neg_of_pos margin_pos),
    margin_pos.trans_le hH⟩

private theorem stationary_signs {c : Row} (hc : check c = true) {t a : ℝ} (ht : c.scales.Holds t)
    (ha : c.anchors.Holds a) :
    0 < deriv (normalizedCost t) c.ratios.lo * ((c.ratios.lo:ℝ)-a) -
      2 * (normalizedCost t c.ratios.lo-normalizedCost t a) ∧
    deriv (normalizedCost t) c.ratios.hi * ((c.ratios.hi:ℝ)-a) -
      2 * (normalizedCost t c.ratios.hi-normalizedCost t a) < 0 := by
  have hv := valid_of_check hc
  have ht' := (Row.scale_mem hv ht).2
  simp only [check, Bool.and_eq_true] at hc
  have hL := above_sound ht ha (holds_point c.ratios.lo) hc.1.1.1.1.2
  have hH := below_sound ht ha (holds_point c.ratios.hi) hc.1.1.1.2
  rw [eval_stationary ht' (Row.anchor_mem hv ha) (Row.ratio_mem hv (Row.ratioLo_holds hv))] at hL
  rw [eval_stationary ht' (Row.anchor_mem hv ha) (Row.ratio_mem hv (Row.ratioHi_holds hv))] at hH
  exact ⟨margin_pos.trans_le hL,
    hH.trans_lt (by simpa only [Rat.cast_neg] using neg_neg_of_pos margin_pos)⟩

private theorem reduced_slope_sign {c : Row} (hc : check c = true) {t a b : ℝ} (ht : c.scales.Holds t)
    (ha : c.anchors.Holds a) (hb : c.ratios.Holds b) :
    0 < deriv (deriv (normalizedCost t)) a ∧
    deriv (fun u => deriv (normalizedCost u) a) t < 0 ∧
    (deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t) /
        (a-b)^2 + 2*(64+8*(1-t)) *
          deriv (fun u => deriv (normalizedCost u) a) t /
            ((a-b) * deriv (deriv (normalizedCost t)) a) < 0 := by
  have hv := valid_of_check hc
  have ht' := (Row.scale_mem hv ht).2
  simp only [check, Bool.and_eq_true] at hc
  have hC := above_sound ht ha hb hc.1.1.2
  have hM := below_sound ht ha hb hc.1.2
  have hS := below_sound ht ha hb hc.2
  rw [eval_curvature ht' (Row.anchor_mem hv ha)] at hC
  rw [eval_mixed ht' (Row.anchor_mem hv ha)] at hM
  have hba := Row.ratio_lt_anchor hv ha hb
  rw [eval_slope ht' (Row.anchor_mem hv ha) (Row.ratio_mem hv hb) hba] at hS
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

private theorem slope_sign {c : Row} (hc : check c = true) {t a b : ℝ} (ht : c.scales.Holds t)
    (ha : c.anchors.Holds a) (hb : c.ratios.Holds b)
    (hm : IsMinOn (normalizedCost t) (Ioo 0 1) a) :
    0 < deriv (deriv (normalizedCost t)) a ∧
    (deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t) /
        (a-b)^2 + 2*(normalizedCost t b-normalizedCost t a) *
          deriv (fun u => deriv (normalizedCost u) a) t /
            ((a-b)^3 * deriv (deriv (normalizedCost t)) a) < 0 := by
  have hv := valid_of_check hc
  obtain ⟨hC,hM,hS⟩ := reduced_slope_sign hc ht ha hb
  have hgap := normalized_gap_lower (Row.scale_mem hv ht) (Row.anchor_mem hv ha)
    (Row.ratio_mem hv hb) hm
  let d := a-b
  let C := deriv (deriv (normalizedCost t)) a
  let M := deriv (fun u => deriv (normalizedCost u) a) t
  have hd : 0 < d := sub_pos.mpr (Row.ratio_lt_anchor hv ha hb)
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
  (costPair costPair_smooth cost_differentiableAt gapStationaryEquation
    hasDerivAt_gap_of_off_diagonal costRadial_smooth implicit_branch_with_derivative)

noncomputable section

private theorem bound_actual_a {c : Row} (hc : check c = true) {t a : ℝ} (ht : c.scales.Holds t) (ha : a ∈ Ioo (0:ℝ) 1)
    (ham : IsMinOn (normalizedCost t) (Ioo (0:ℝ) 1) a) :
    c.anchors.Holds a := by
  have hv := valid_of_check hc
  have hs := Row.scale_mem hv ht
  have hl := Row.anchor_mem hv (Row.anchorLo_holds hv)
  have hh := Row.anchor_mem hv (Row.anchorHi_holds hv)
  obtain ⟨hlo,hhi⟩ := radial_signs hc ht
  exact Ioo_subset_Icc_self (minimizer_bracket_of_test_derivatives
    (normalizedCost_strictConvex hs) hl hh ha ham
    (cost_differentiableAt ha (positiveRad hs.2 ha))
    (cost_differentiableAt hl (positiveRad hs.2 hl)).hasDerivAt
    (cost_differentiableAt hh (positiveRad hs.2 hh)).hasDerivAt
    hlo hhi)

private theorem bound_actual_b {c : Row} (hc : check c = true) {t a b : ℝ} (ht : c.scales.Holds t)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (ham : IsMinOn (normalizedCost t) (Ioo (0:ℝ) 1) a)
    (hbm : IsMinOn (quadraticGapQuotient (normalizedCost t) a) (Ioo (0:ℝ) 1) b) :
    c.ratios.Holds b := by
  have hv := valid_of_check hc
  have ht' := Row.scale_mem hv ht
  have hs := ht'
  obtain ⟨a₀, ha₀, hu, hcv, _⟩ := scale_gap_quotient_unique ht'
  have ha₀' : a₀ ∈ Ioo (0:ℝ) 1 := ⟨lt_trans (by norm_num) ha₀.1, ha₀.2⟩
  have ha₀m := normalize_minimizer ht' ha₀' ((hu (a₀, 1)).mpr rfl).2
  have hea := (normalizedCost_strictConvex ht').eq_of_isMinOn ham ha₀m ha ha₀'
  have hconv : StrictConvexOn ℝ (Ioo (0:ℝ) 1) (quadraticGapQuotient (normalizedCost t) a) := by
    rwa [hea]
  obtain ⟨a₁, ha₁, hu₁, _, _, hleft⟩ := scale_gap_quotient_minimizer_left ht'
  have ha₁' : a₁ ∈ Ioo (0:ℝ) 1 := ⟨lt_trans (by norm_num) ha₁.1, ha₁.2⟩
  have ha₁m := normalize_minimizer ht' ha₁' ((hu₁ (a₁, 1)).mpr rfl).2
  have hea₁ := (normalizedCost_strictConvex ht').eq_of_isMinOn ham ha₁m ha ha₁'
  have hba : b < a := by
    rw [hea₁]
    exact hleft b hb (hea₁ ▸ hbm)
  have haR := bound_actual_a hc ht ha ham
  have hL := Row.ratioLo_holds hv
  have hH := Row.ratioHi_holds hv
  have hl := Row.ratio_mem hv hL
  have hh := Row.ratio_mem hv hH
  have hla := Row.ratio_lt_anchor hv haR hL
  have hha := Row.ratio_lt_anchor hv haR hH
  obtain ⟨hlo,hhi⟩ := stationary_signs hc ht haR
  have hd (r : ℝ) (hr : r ∈ Ioo 0 1) (hra : r < a) :=
    hasDerivAt_gap_of_off_diagonal hra.ne (cost_differentiableAt hr (positiveRad hs.2 hr))
  have hLn : gapStationaryEquation (fun _ => a) (t, (c.ratios.lo:ℝ)) / ((c.ratios.lo:ℝ)-a)^3 < 0 := by
    apply div_neg_of_pos_of_neg
    · unfold gapStationaryEquation
      exact hlo
    · exact Odd.pow_neg (by decide) (sub_neg.mpr hla)
  have hHp : 0 < gapStationaryEquation (fun _ => a) (t, (c.ratios.hi:ℝ)) / ((c.ratios.hi:ℝ)-a)^3 := by
    apply div_pos_of_neg_of_neg
    · unfold gapStationaryEquation
      exact hhi
    · exact Odd.pow_neg (by decide) (sub_neg.mpr hha)
  exact Ioo_subset_Icc_self (minimizer_bracket_of_test_derivatives hconv hl hh hb hbm
    (hd b hb hba).differentiableAt (hd _ hl hla) (hd _ hh hha) hLn hHp)

private theorem actual_a_derivative {c : Row} (hc : check c = true) {a : ℝ → ℝ}
    (hopt : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    {t : ℝ} (ht : c.scales.Holds t) :
    HasDerivWithinAt a
      (-deriv (fun u => deriv (normalizedCost u) (a t)) t / deriv (deriv (normalizedCost t)) (a t))
      (Icc (c.scales.lo : ℝ) c.scales.hi) t := by
  have hv := valid_of_check hc
  have hs := Row.scale_mem hv ht
  obtain ⟨ha,ham⟩ := hopt t hs
  have hp := positiveRad hs.2 ha
  have haR := bound_actual_a hc ht ha ham
  have hstat := (ham.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  have hdpos := (reduced_slope_sign hc ht haR (Row.ratioLo_holds hv)).1
  have hSmooth := costRadial_smooth (p := (t,a t)) ha hp
  have hDiff : DifferentiableAt ℝ (fun r => deriv (normalizedCost t) r) (a t) :=
    (hSmooth.differentiableAt (by norm_num)).comp (a t)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (a t)).differentiableAt
  obtain ⟨A, hAt, hAs, hAz, hAd⟩ := implicit_branch_with_derivative
    (equation := fun q => deriv (normalizedCost q.1) q.2)
    hSmooth hstat hDiff.hasDerivAt hdpos.ne'
  have hAm : ∀ᶠ u in 𝓝 t, A u ∈ Ioo 0 1 := by
    apply hAs.continuousAt
    rw [hAt]
    exact isOpen_Ioo.mem_nhds ha
  have hAe : A =ᶠ[𝓝[Icc (c.scales.lo : ℝ) c.scales.hi] t] a := by
    have hmem : ∀ᶠ u in 𝓝[Icc (c.scales.lo : ℝ) c.scales.hi] t, c.scales.Holds u := self_mem_nhdsWithin
    filter_upwards [hmem,hAm.filter_mono nhdsWithin_le_nhds,hAz.filter_mono nhdsWithin_le_nhds] with u hu hU hZ
    have hU' := Row.scale_mem hv hu
    obtain ⟨hau, hauM⟩ := hopt u hU'
    have hc := normalizedCost_strictConvex hU'
    have hmin : IsMinOn (normalizedCost u) (Ioo 0 1) (A u) := by
      apply hc.convexOn.isMinOn_of_rightDeriv_eq_zero
      · simpa only [interior_Ioo] using hU
      · have hhd := (cost_differentiableAt hU (positiveRad hU'.2 hU)).hasDerivAt
        rw [hZ] at hhd
        exact hhd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
    exact hc.eq_of_isMinOn hmin hauM hU hau
  exact hAd.hasDerivWithinAt.congr_of_eventuallyEq hAe.symm hAt.symm


private theorem fixed_b_slope {c : Row} (hc : check c = true) {a : ℝ → ℝ}
    (hopt : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    {t b : ℝ} (ht : c.scales.Holds t) (hb : c.ratios.Holds b) :
    ∃ m < 0, HasDerivWithinAt
      (fun u => quadraticGapQuotient (normalizedCost u) (a u) b) m (Icc (c.scales.lo : ℝ) c.scales.hi) t := by
  have hv := valid_of_check hc
  have hs := Row.scale_mem hv ht
  obtain ⟨ha,ham⟩ := hopt t hs
  have haR := bound_actual_a hc ht ha ham
  have hb' := Row.ratio_mem hv hb
  let ap := -deriv (fun u => deriv (normalizedCost u) (a t)) t /
    deriv (deriv (normalizedCost t)) (a t)
  let ga := deriv (fun u => normalizedCost u (a t)) t
  let gb := deriv (fun u => normalizedCost u b) t
  have hA : HasDerivWithinAt a ap (Icc (c.scales.lo : ℝ) c.scales.hi) t := actual_a_derivative hc hopt ht
  have hp := positiveRad hs.2 ha
  have hfd := ((costPair_smooth (p := (t,a t)) ha hp).differentiableAt (by norm_num)).hasFDerivAt
  let L := fderiv ℝ costPair (t,a t)
  have h₁ : L (1,0) = ga := by
    have hc := hfd.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t (a t))
    exact hc.hasDerivAt.deriv.symm
  have h₂ : L (0,1) = 0 := by
    have hc := hfd.comp (a t) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (a t))
    exact hc.hasDerivAt.deriv.symm.trans ((ham.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero)
  have hDiffPairB : DifferentiableAt ℝ costPair (t,b) :=
    (costPair_smooth hb' (positiveRad hs.2 hb')).differentiableAt (by norm_num)
  have hDiffB : DifferentiableAt ℝ (fun u => normalizedCost u b) t := by
    change DifferentiableAt ℝ (costPair ∘ (fun u : ℝ => (u,b))) t
    exact hDiffPairB.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t b).differentiableAt
  have hbv : HasDerivWithinAt (fun u => normalizedCost u b) gb (Icc (c.scales.lo : ℝ) c.scales.hi) t :=
    hDiffB.hasDerivAt.hasDerivWithinAt
  have hav : HasDerivWithinAt (fun u => normalizedCost u (a u)) ga (Icc (c.scales.lo : ℝ) c.scales.hi) t := by
    have hpair := (hasDerivAt_id t).hasDerivWithinAt.prodMk hA
    have hh := hfd.comp_hasDerivWithinAt t hpair
    have hsplit : ((1,ap) : ℝ × ℝ) = ((1,0) : ℝ × ℝ) + ap • ((0,1) : ℝ × ℝ) := by
      apply Prod.ext
      · change (1:ℝ) = 1+ap*0
        ring
      · change ap = 0+ap*1
        ring
    change HasDerivWithinAt (fun u => normalizedCost u (a u)) (L (1,ap)) _ _ at hh
    rwa [hsplit,map_add,map_smul,h₁,h₂,smul_zero,add_zero] at hh
  have hba (u) (hu : u ∈ Icc (c.scales.lo : ℝ) c.scales.hi) : b < a u := by
    obtain ⟨hau, hamu⟩ := hopt u (Row.scale_mem hv hu)
    exact Row.ratio_lt_anchor hv (bound_actual_a hc hu hau hamu) hb
  let d := a t - b
  let m := (gb-ga)/d^2 - 2*(normalizedCost t b-normalizedCost t (a t))*ap/d^3
  have hd : 0 < d := sub_pos.mpr (hba t ht)
  have hexpr : m =
      (gb-ga)/d^2 + 2*(normalizedCost t b-normalizedCost t (a t))*
        deriv (fun u => deriv (normalizedCost u) (a t)) t /
          (d^3 * deriv (deriv (normalizedCost t)) (a t)) := by
    have hcurv := (slope_sign hc ht haR hb ham).1
    dsimp only [m,ap]
    field_simp [hcurv.ne',hd.ne']
    ring
  refine ⟨m, ?_, ?_⟩
  · rw [hexpr]
    exact (slope_sign hc ht haR hb ham).2
  have hden := (hA.sub_const b).pow 2
  have h := (hbv.fun_sub hav).fun_div hden (pow_ne_zero 2 hd.ne')
  have hf : HasDerivWithinAt
      (fun u => (normalizedCost u b-normalizedCost u (a u))/(a u-b)^2) m
      (Icc (c.scales.lo : ℝ) c.scales.hi) t := by
    convert h using 1
    dsimp only [m,d]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    field_simp [show a t-b ≠ 0 from hd.ne']
  apply hf.congr
  · intro u hu
    rw [quadraticGapQuotient,ite_eq_right (hba u hu).ne,show b-a u = -(a u-b) by ring,neg_sq]
  · rw [quadraticGapQuotient,ite_eq_right (hba t ht).ne,show b-a t = -(a t-b) by ring,neg_sq]


end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingIntermediateGapComparison

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingIntermediateGapComparison

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison.RationalBox
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient (quadraticGapQuotient)

private theorem local_anti {c : Row} (hc : check c = true) {a b : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0:ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t)) :
    StrictAntiOn (fun t => quadraticGapQuotient (normalizedCost t) (a t) (b t))
      (Icc (c.scales.lo : ℝ) c.scales.hi) := by
  have hv := valid_of_check hc
  intro x hx y hy hxy
  obtain ⟨hax,ham⟩ := ha x (Row.scale_mem hv hx)
  obtain ⟨hbx,hbm⟩ := hb x (Row.scale_mem hv hx)
  have hBox := bound_actual_b hc hx hax hbx ham hbm
  have hanti : StrictAntiOn (fun u => quadraticGapQuotient (normalizedCost u) (a u) (b x))
      (Icc (c.scales.lo : ℝ) c.scales.hi) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro u hu
      obtain ⟨m,_,hm⟩ := fixed_b_slope hc ha hu hBox
      exact hm.continuousWithinAt
    · rw [interior_Icc]
      intro u hu
      obtain ⟨m,hn,hm⟩ := fixed_b_slope hc ha (Ioo_subset_Icc_self hu) hBox
      rw [(hm.hasDerivAt (Icc_mem_nhds hu.1 hu.2)).deriv]
      exact hn
  exact lt_of_le_of_lt ((hb y (Row.scale_mem hv hy)).2 hbx) (hanti hx hy hxy)

private def chainCheck (last : Nat) : Nat → List Row → Bool
  | start, [] => decide (start = last)
  | start, c :: rest =>
    decide (start = c.tLo ∧ c.tLo ≤ c.tHi) && check c && chainCheck last c.tHi rest

private theorem real_endpoint_mono : Monotone (fun i => (endpoint i : ℝ)) := by
  intro i j h
  simp only [endpoint, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem chain_sound {f : ℝ → ℝ} {last : Nat} (cells : List Row)
    (hcell : ∀ c : Row, check c = true → StrictAntiOn f
      (Icc (c.scales.lo : ℝ) c.scales.hi))
    {start : Nat} (hc : chainCheck last start cells = true) :
    start ≤ last ∧ StrictAntiOn f (Icc (endpoint start : ℝ) (endpoint last : ℝ)) := by
  induction cells generalizing start with
  | nil =>
    have h : start = last := by simpa [chainCheck] using hc
    subst start
    refine ⟨le_rfl, ?_⟩
    intro x hx y hy hlt
    exact False.elim ((not_lt_of_ge (hy.2.trans hx.1)) hlt)
  | cons c rest ih =>
    have h := hc
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h₀⟩, hC⟩, hR⟩ := h
    obtain ⟨h₁, hAnti⟩ := ih hR
    have h₀' := real_endpoint_mono h₀
    have h₁' := real_endpoint_mono h₁
    refine ⟨h₀.trans h₁, ?_⟩
    rw [← Icc_union_Icc_eq_Icc h₀' h₁']
    exact (hcell c hC).union hAnti
      ⟨⟨h₀',le_rfl⟩,fun _ hx => hx.2⟩ ⟨⟨le_rfl,h₁'⟩,fun _ hx => hx.1⟩

private theorem chain_append {a b c : Nat} {xs ys : List Row}
    (hx : chainCheck b a xs = true) (hy : chainCheck c b ys = true) :
    chainCheck c a (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
    have he : a = b := by simpa [chainCheck] using hx
    simpa [he] using hy
  | cons row rows ih =>
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq, List.cons_append] at hx ⊢
    exact ⟨hx.1,ih hx.2⟩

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
  simpa only [hl,hh] using h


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
