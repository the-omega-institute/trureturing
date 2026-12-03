/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.SpecificFunctions.Basic]
   utility: none
   digest: Prove uniqueness of the three-point anchored Nyman optimum at each positive scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The positive-scale three-reading cost has a unique optimal design. -/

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

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
