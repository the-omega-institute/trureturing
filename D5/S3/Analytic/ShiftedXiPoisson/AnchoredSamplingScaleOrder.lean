/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingScaleOrder
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingScaleOrder
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: Prove strict ordering of the optimal inner Nyman sampling ratio as the scale increases. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The optimal inner ratio for the three original readings strictly increases with scale. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped Matrix.Norms.Operator

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder

open AnchoredSamplingStability (samplingMatrix)
open AnchoredSamplingUniqueness (normalizedCost normalize_minimizer)

private def roots (s t x : ℝ) : ℝ := Real.sqrt (1 - s * x) + Real.sqrt (1 - t * x)

private def gapWeight (s t x : ℝ) : ℝ := 1 / (x * (1 - x) * roots s t x) + 1 / (4 * x)

private theorem root_positive {t x : ℝ} (ht : t ≤ 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < 1 - t * x :=
  sub_pos.mpr ((mul_le_of_le_one_left hx.1.le ht).trans_lt hx.2)

private theorem root_hasDerivAt {t x : ℝ} (ht : t ≤ 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => Real.sqrt (1 - t * x)) (-t / (2 * Real.sqrt (1 - t * x))) x := by
  have h : HasDerivAt (fun x : ℝ => 1 - t * x) (-t) x := by
    change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - (fun y => t * y)) (-t) x
    simpa only [id_eq, mul_one, zero_sub] using
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul t)
  simpa only [Pi.sub_apply, div_eq_mul_inv, mul_comm] using
    h.sqrt (root_positive ht hx).ne'

private theorem root_le_one {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    Real.sqrt (1 - t * x) ≤ 1 := by
  simpa using Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (mul_nonneg ht hx))

private theorem gap_hasDeriv_pos {s t x : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ico (2 / 3 : ℝ) 1) :
    0 < deriv (gapWeight s t) x := by
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  let r := roots s t x
  let d := -s / (2 * Real.sqrt (1 - s * x)) + -t / (2 * Real.sqrt (1 - t * x))
  have hr : 0 < r := add_pos (Real.sqrt_pos.2 (root_positive hs.2 hx'))
    (Real.sqrt_pos.2 (root_positive ht.2 hx'))
  have hr₂ : r ≤ 2 := by
    have h := add_le_add (root_le_one hs.1 hx'.1.le) (root_le_one ht.1 hx'.1.le)
    convert h using 1 <;> norm_num [r, roots]
  have hd : d ≤ 0 := add_nonpos
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) (by positivity))
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1) (by positivity))
  have hA : 0 < x * (1 - x) := mul_pos hx'.1 (sub_pos.mpr hx'.2)
  have hroot : HasDerivAt (roots s t) d x :=
    (root_hasDerivAt hs.2 hx').add (root_hasDerivAt ht.2 hx')
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - id) (-1) x
    simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hprod : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x := by
    convert (hasDerivAt_id x).mul hsub using 1
    · ext y
      rfl
    · change 1 - 2*x = 1 * (1 - x) + x * (-1)
      ring
  have hden := hprod.mul hroot
  have h4 := (hasDerivAt_id x).const_mul (4 : ℝ)
  have hk : 0 < x * (1 - x) * r := mul_pos hA hr
  have hk4 : 0 < 4 * x := mul_pos (by norm_num) hx'.1
  have hG := ((hasDerivAt_const x (1 : ℝ)).div hden hk.ne').add
    ((hasDerivAt_const x (1 : ℝ)).div h4 hk4.ne')
  have hval :
      deriv (gapWeight s t) x =
        -((1 - 2 * x) * r + (x * (1 - x)) * d) / (x * (1 - x) * r) ^ 2 -
        4 / (4 * x)^2 := by
    change deriv ((fun _ : ℝ => (1 : ℝ)) / ((fun y : ℝ => y * (1 - y)) * roots s t) +
      (fun _ : ℝ => (1 : ℝ)) / (fun y => 4 * y)) x = _
    simpa only [r, Pi.div_apply, Pi.mul_apply, Pi.add_apply, id_eq,
      zero_mul, one_mul, zero_sub, mul_one, zero_add, sub_eq_add_neg, neg_div] using hG.deriv
  rw [hval, sub_pos]
  have hcoef : 0 < (x * (1 - x) * r) ^ 2 := pow_pos hk 2
  have h4coef : 0 < (4 * x) ^ 2 := pow_pos hk4 2
  apply (div_lt_div_iff₀ h4coef hcoef).2
  have hx3 : 0 < 1 - x := sub_pos.mpr hx'.2
  have hsmall : (1 - x)^2 * r ≤ 2 / 9 := calc
    (1 - x)^2 * r ≤ (1 / 3 : ℝ)^2 * 2 := mul_le_mul
      (pow_le_pow_left₀ hx3.le (by linarith [hx.1]) _) hr₂ hr.le (by positivity)
    _ = _ := by norm_num
  have hbig : (1 - x)^2 * r < 4 * (2 * x - 1) := by linarith [hx.1]
  have H := mul_lt_mul_of_pos_left hbig (mul_pos (pow_pos hx'.1 2) hr)
  have P := mul_nonpos_of_nonneg_of_nonpos hA.le hd
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h4coef.le P]

private theorem gap_rationalization {s t x : ℝ} (hs : s ≤ 1) (ht : t ≤ 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    normalizedCost t x - normalizedCost s x = -(t - s) * gapWeight s t x := by
  let u := Real.sqrt (1 - s * x)
  let v := Real.sqrt (1 - t * x)
  have hu : 0 < u := Real.sqrt_pos.2 (root_positive hs hx)
  have hv : 0 < v := Real.sqrt_pos.2 (root_positive ht hx)
  have hu2 : u^2 = 1 - s * x := Real.sq_sqrt (root_positive hs hx).le
  have hv2 : v^2 = 1 - t * x := Real.sq_sqrt (root_positive ht hx).le
  have hsum : 0 < u + v := add_pos hu hv
  have hdiff : (v - u) * (u + v) = -(t - s) * x := by nlinarith
  unfold normalizedCost gapWeight roots
  change (1 + v) / (x ^ 2 * (1 - x)) - t / (4 * x) -
    ((1 + u) / (x ^ 2 * (1 - x)) - s / (4 * x)) = _
  change _ = -(t - s) * (1 / (x * (1 - x) * (u + v)) + 1 / (4 * x))
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne', hsum.ne']
  linear_combination 4 * hdiff

private theorem normalizedCost_differentiableAt {t x : ℝ} (ht : t ≤ 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (normalizedCost t) x := by
  have hroot := (root_hasDerivAt ht hx).differentiableAt
  have hden : DifferentiableAt ℝ (fun y : ℝ => y ^ 2 * (1 - y)) x := by fun_prop
  have hden₄ : DifferentiableAt ℝ (fun y : ℝ => 4 * y) x := by fun_prop
  have hleft : DifferentiableAt ℝ (fun y : ℝ => 1 + Real.sqrt (1 - t * y)) x :=
    hroot.const_add _
  have h1 : x ^ 2 * (1 - x) ≠ 0 := (mul_pos (pow_pos hx.1 2) (sub_pos.mpr hx.2)).ne'
  have h2 : 4 * x ≠ 0 := (mul_pos (by norm_num) hx.1).ne'
  have hconst : DifferentiableAt ℝ (fun _ : ℝ => t) x := differentiableAt_const t
  exact (hleft.div hden h1).sub (hconst.div hden₄ h2)

private theorem gap_deriv_negative {s t x : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    (hx : x ∈ Ioo (2 / 3 : ℝ) 1) :
    deriv (fun y => normalizedCost t y - normalizedCost s y) x < 0 := by
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hfun : (fun y => normalizedCost t y - normalizedCost s y) =ᶠ[nhds x]
      fun y => -(t - s) * gapWeight s t y := by
    filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
    exact gap_rationalization (hst.le.trans ht) ht hy
  rw [hfun.deriv_eq, deriv_const_mul_field]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hst))
    (gap_hasDeriv_pos ⟨hs.le, hst.le.trans ht⟩ ⟨hs.le.trans hst.le, ht⟩ ⟨hx.1.le, hx.2⟩)

/-- The optimal inner sampling ratio strictly increases with the positive scale. -/
theorem three_anchored_optima_strictly_ordered {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ 1) {z w : ℝ × ℝ}
    (hz : 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1) (hw : 0 < w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1) :
    let costS (p : ℝ × ℝ) :=
      Real.pi * (s ^ 3 * ‖(samplingMatrix (![p.1, p.2] : Fin 2 → ℝ) s)⁻¹‖)
    let costT (p : ℝ × ℝ) :=
      Real.pi * (t ^ 3 * ‖(samplingMatrix (![p.1, p.2] : Fin 2 → ℝ) t)⁻¹‖)
    let designs : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}
    IsMinOn costS designs z → IsMinOn costT designs w → z.1 < w.1 := by
  intro _ _ _ hzmin hwmin
  have hsc : s ∈ Ioc (0 : ℝ) 1 := ⟨hs, hst.le.trans ht⟩
  have htc : t ∈ Ioc (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
  rcases z with ⟨x, u⟩
  rcases w with ⟨y, v⟩
  obtain ⟨hu, hx₂⟩ := (AnchoredOptimalSampling.optimal_three_anchored_ratios hsc).2
    (x, u) hz hzmin
  obtain ⟨hv, hy₂⟩ := (AnchoredOptimalSampling.optimal_three_anchored_ratios htc).2
    (y, v) hw hwmin
  change u = 1 at hu
  change v = 1 at hv
  subst u
  subst v
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.1⟩
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨hw.1, hw.2.1⟩
  have hx' : x ∈ Ioo (2 / 3 : ℝ) 1 := ⟨hx₂, hx.2⟩
  have hy' : y ∈ Ioo (2 / 3 : ℝ) 1 := ⟨hy₂, hy.2⟩
  have hminS := normalize_minimizer hsc hx hzmin
  have hminT := normalize_minimizer htc hy hwmin
  have hanti : StrictAntiOn (fun r => normalizedCost t r - normalizedCost s r) (Ioo (2 / 3 : ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro r hr
      have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
      exact ((normalizedCost_differentiableAt ht hr').sub
        (normalizedCost_differentiableAt hsc.2 hr')).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioo] at hr
      exact gap_deriv_negative hs hst ht hr
  change x < y
  rcases lt_trichotomy x y with hxy | heq | hyx
  · exact hxy
  · subst y
    have hzeroS := (hminS.isLocalMin (Ioo_mem_nhds hx.1 hx.2)).deriv_eq_zero
    have hzeroT := (hminT.isLocalMin (Ioo_mem_nhds hx.1 hx.2)).deriv_eq_zero
    have hneg := gap_deriv_negative hs hst ht hx'
    change deriv (normalizedCost t - normalizedCost s) x < 0 at hneg
    rw [deriv_sub (normalizedCost_differentiableAt ht hx)
      (normalizedCost_differentiableAt hsc.2 hx), hzeroT, hzeroS, sub_self] at hneg
    exact (lt_irrefl _ hneg).elim
  · have hreverse := hanti hy' hx' hyx
    have hsmin : normalizedCost s x ≤ normalizedCost s y := hminS hy
    have htmin : normalizedCost t y ≤ normalizedCost t x := hminT hx
    dsimp at hreverse
    linarith

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder
