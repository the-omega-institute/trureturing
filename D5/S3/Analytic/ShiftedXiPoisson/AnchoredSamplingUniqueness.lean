/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.SpecificFunctions.Basic]
   utility: none
   digest: Prove uniqueness and strict scale ordering of the three-point anchored Nyman optimum. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The positive-scale three-reading cost has a unique optimal design, and the optimal
inner ratio strictly increases with scale. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped Matrix.Norms.Operator

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness

open AnchoredSamplingStability (samplingMatrix three_anchored_inverse_norm)
open AnchoredOptimalSampling (optimal_three_anchored_ratios threeDesignCost)

private def normalizedCost (t x : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - t * x)) / (x ^ 2 * (1 - x)) - t / (4 * x)

private theorem convex_negLog_affine (a b : ℝ)
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < a + b * x) :
    ConvexOn ℝ (Ioo 0 1) (fun x => -Real.log (a + b * x)) := by
  let f : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap a (a + b)
  have hf_eq (x : ℝ) : f x = a + b * x := by
    change AffineMap.lineMap a (a + b) x = a + b * x
    rw [AffineMap.lineMap_apply_ring']
    ring
  have hlog := (strictConcaveOn_log_Ioi.concaveOn.neg.comp_affineMap f).subset
    (show Ioo (0 : ℝ) 1 ⊆ f ⁻¹' Ioi (0 : ℝ) from fun x hx => by
      change 0 < f x
      rw [hf_eq]
      exact hf x hx)
    (convex_Ioo ..)
  exact hlog.congr (fun x _ => by simp [hf_eq])

private theorem strictConvex_negLog :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun x => -Real.log x) :=
  (strictConcaveOn_log_Ioi.subset (fun _ hx => hx.1) (convex_Ioo ..)).neg

private theorem convex_exp_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo 0 1) f) :
    ConvexOn ℝ (Ioo 0 1) (fun x => Real.exp (f x)) := by
  have himage := (hf.1.isPreconnected.image f (hf.continuousOn isOpen_Ioo)).convex
  exact (convexOn_exp.subset (subset_univ _) himage).comp hf (Real.exp_monotone.monotoneOn _)

private theorem strictConvex_exp_strictConvex {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo 0 1) f) :
    StrictConvexOn ℝ (Ioo 0 1) (fun x => Real.exp (f x)) := by
  have himage := (hf.1.isPreconnected.image f (hf.convexOn.continuousOn isOpen_Ioo)).convex
  exact (convexOn_exp.subset (subset_univ _) himage).comp_strictConvexOn hf
    (Real.exp_strictMono.strictMonoOn _)

private theorem normalizedCost_strictConvex {t : ℝ} (ht : t ∈ Ioc 0 1) :
    StrictConvexOn ℝ (Ioo 0 1) (normalizedCost t) := by
  let u (x : ℝ) := -Real.log x
  let v (x : ℝ) := -Real.log (1 - x)
  let w (x : ℝ) := -Real.log (1 - t * x) / 2
  have hu : StrictConvexOn ℝ (Ioo 0 1) u := strictConvex_negLog
  have hv : ConvexOn ℝ (Ioo 0 1) v := by
    simpa only [v, neg_one_mul, sub_eq_add_neg] using
      convex_negLog_affine 1 (-1) (fun x hx => by linarith [hx.2])
  have hw : ConvexOn ℝ (Ioo 0 1) w := by
    have h := convex_negLog_affine 1 (-t) (fun x hx => by
      have htx := mul_le_of_le_one_left hx.1.le ht.2
      nlinarith only [htx, hx.2])
    convert h.smul (c := 1 / 2) (by norm_num) using 1
    ext x
    simp only [w, smul_eq_mul, neg_mul, sub_eq_add_neg]
    ring
  have hp : StrictConvexOn ℝ (Ioo 0 1) (u + u) := hu.add hu
  have hA : ConvexOn ℝ (Ioo 0 1) fun x => (1 - t / 4) * Real.exp (u x) :=
    (convex_exp_convex hu.convexOn).smul (by linarith [ht.2])
  have hB : ConvexOn ℝ (Ioo 0 1) fun x => t * Real.exp ((u + u + w) x) :=
    (convex_exp_convex (hp.convexOn.add hw)).smul ht.1.le
  have hC : ConvexOn ℝ (Ioo 0 1) fun x => (1 - t) * Real.exp ((u + u + v + w) x) :=
    (convex_exp_convex ((hp.convexOn.add hv).add hw)).smul (sub_nonneg.mpr ht.2)
  have H := ((((strictConvex_exp_strictConvex hp).add_convexOn hA).add_convexOn
    (convex_exp_convex hv)).add_convexOn hB).add_convexOn hC
  apply H.congr
  intro x hx
  have hbase : 0 < 1 - t * x := sub_pos.mpr ((mul_le_of_le_one_left hx.1.le ht.2).trans_lt hx.2)
  have hs : 0 < Real.sqrt (1 - t * x) := Real.sqrt_pos.2 hbase
  have hh : Real.exp (w x) = (Real.sqrt (1 - t * x))⁻¹ := by
    have h : -(Real.log (1 - t * x)) / 2 = -(Real.log (1 - t * x) * (1 / 2)) := by ring
    dsimp only [w]
    rw [h, Real.exp_neg, ← Real.rpow_def_of_pos hbase, Real.sqrt_eq_rpow]
  dsimp only [Pi.add_apply]
  simp only [Real.exp_add, u, v, Real.exp_neg, Real.exp_log hx.1,
    Real.exp_log (sub_pos.mpr hx.2), hh]
  unfold normalizedCost
  let s := Real.sqrt (1 - t * x)
  change x⁻¹ * x⁻¹ + (1 - t / 4) * x⁻¹ + (1 - x)⁻¹ +
    t * (x⁻¹ * x⁻¹ * s⁻¹) + (1 - t) * (x⁻¹ * x⁻¹ * (1 - x)⁻¹ * s⁻¹) =
      (1 + s) / (x ^ 2 * (1 - x)) - t / (4 * x)
  have hss : s ^ 2 = 1 - t * x := Real.sq_sqrt hbase.le
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne', hs.ne']
  have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  linear_combination -4 * s⁻¹ * hss + 4 * s * hinv

private def legalRatios : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1}

private theorem samplingCost_normalize {t x : ℝ} (ht : t ∈ Ioc 0 1) (hx : x ∈ Ioo 0 1) :
    threeDesignCost t x 1 = (8 - 2 * t) * normalizedCost t x + t ^ 2 / 2 := by
  unfold threeDesignCost normalizedCost
  rw [three_anchored_inverse_norm ht hx.1 hx.2 le_rfl]
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private theorem normalize_minimizer {t x : ℝ} (ht : t ∈ Ioc 0 1) (hx : x ∈ Ioo 0 1)
    (hmin : IsMinOn (fun z : ℝ × ℝ => threeDesignCost t z.1 z.2) legalRatios (x, 1)) :
    IsMinOn (normalizedCost t) (Ioo 0 1) x := by
  intro u hu
  have h := hmin (show (u, 1) ∈ legalRatios from ⟨hu.1, hu.2, le_rfl⟩)
  change threeDesignCost t x 1 ≤ threeDesignCost t u 1 at h
  rw [samplingCost_normalize ht hx, samplingCost_normalize ht hu] at h
  have hpos : 0 < 8 - 2 * t := by linarith [ht.2]
  exact (mul_le_mul_iff_right₀ hpos).mp (le_of_add_le_add_right h)

private theorem sampling_unique {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ∃! z, z ∈ legalRatios ∧ IsMinOn (fun z : ℝ × ℝ => threeDesignCost t z.1 z.2) legalRatios z := by
  have h := optimal_three_anchored_ratios ht
  let cost (z : ℝ × ℝ) := threeDesignCost t z.1 z.2
  change (∃ z ∈ legalRatios, IsMinOn cost legalRatios z) ∧
    ∀ z ∈ legalRatios, IsMinOn (fun z : ℝ × ℝ => threeDesignCost t z.1 z.2) legalRatios z → z.2 = 1 ∧ 2 / 3 < z.1 at h
  obtain ⟨⟨z, hz, hzmin⟩, hpos⟩ := h
  refine ⟨z, ⟨hz, hzmin⟩, ?_⟩
  rintro u ⟨hu, humin⟩
  obtain ⟨x, r⟩ := z
  obtain ⟨y, s⟩ := u
  have hr := (hpos (x, r) hz hzmin).1
  have hs := (hpos (y, s) hu humin).1
  change r = 1 at hr
  change s = 1 at hs
  subst r
  subst s
  have hx : x ∈ Ioo 0 1 := ⟨hz.1, hz.2.1⟩
  have hy : y ∈ Ioo 0 1 := ⟨hu.1, hu.2.1⟩
  have hxy := (normalizedCost_strictConvex ht).eq_of_isMinOn
    (normalize_minimizer ht hx hzmin) (normalize_minimizer ht hy humin) hx hy
  simp [hxy]

/-- At each positive scale through one, the original three-reading inverse cost is strictly
convex on the outer boundary. Exactly one ordered design minimizes the cost. -/
theorem three_anchored_unique_optimum {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    let cost (z : ℝ × ℝ) :=
      Real.pi * (t ^ 3 * ‖(samplingMatrix (![z.1, z.2] : Fin 2 → ℝ) t)⁻¹‖)
    let designs : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1}
    StrictConvexOn ℝ (Ioo 0 1) (fun x => cost (x, 1)) ∧
      ∃! z, z ∈ designs ∧ IsMinOn cost designs z := by
  change StrictConvexOn ℝ (Ioo 0 1) (fun x => threeDesignCost t x 1) ∧
    ∃! z, z ∈ legalRatios ∧ IsMinOn (fun z : ℝ × ℝ => threeDesignCost t z.1 z.2) legalRatios z
  refine ⟨?_, sampling_unique ht⟩
  have hcvx := normalizedCost_strictConvex ht
  refine ⟨hcvx.1, ?_⟩
  intro x hx y hy hxy p q hp hq hpq
  have hm : p * x + q * y ∈ Ioo 0 1 := hcvx.1 hx hy hp.le hq.le hpq
  change threeDesignCost t (p * x + q * y) 1 <
    p * threeDesignCost t x 1 + q * threeDesignCost t y 1
  rw [samplingCost_normalize ht hm, samplingCost_normalize ht hx, samplingCost_normalize ht hy]
  have hpos : 0 < 8 - 2 * t := by linarith [ht.2]
  have hab := hcvx.2 hx hy hxy hp hq hpq
  change normalizedCost t (p * x + q * y) < p * normalizedCost t x + q * normalizedCost t y at hab
  have hscaled := mul_lt_mul_of_pos_left hab hpos
  linear_combination hscaled - (t ^ 2 / 2) * hpq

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

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
