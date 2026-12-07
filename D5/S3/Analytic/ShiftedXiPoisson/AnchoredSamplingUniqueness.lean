/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.SpecificFunctions.Basic]
   utility: none
   digest: Prove uniqueness of the three-point anchored Nyman optimum at each positive scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The positive-scale three-reading cost has a unique optimal design. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped Matrix.Norms.Operator

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness

open AnchoredSamplingStability (samplingMatrix three_anchored_inverse_norm)
open AnchoredOptimalSampling
  (optimal_three_anchored_ratios threeDesignCost threeDesignCost_eq threeDesignCost_unit
    threeUnitCost threeUnitCost_strictAnti_scale)

def normalizedCost (t x : ℝ) : ℝ :=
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

private theorem reciprocal_residual_tangent {a b : ℝ}
    (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    (a ^ 2)⁻¹ - 3 * a ^ 2 + (-(2 / a ^ 3) - 6 * a) * (b - a) ≤
      (b ^ 2)⁻¹ - 3 * b ^ 2 := by
  have a2 : a ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ ha.1.le ha.2.le 2
  have a3 : a ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ ha.1.le ha.2.le 3
  have b2 : b ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hb.1.le hb.2.le 2
  have b2b : b ^ 2 ≤ b := by
    nlinarith only [mul_nonneg hb.1.le (sub_nonneg.mpr hb.2.le)]
  have hab_a : a ^ 3 * b ^ 2 ≤ a := calc
    a ^ 3 * b ^ 2 = a * (a ^ 2 * b ^ 2) := by ring
    _ ≤ a * (1 * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul a2 b2 (sq_nonneg b) (by norm_num)) ha.1.le
    _ = a := by ring
  have hab_b : a ^ 3 * b ^ 2 ≤ b := calc
    a ^ 3 * b ^ 2 ≤ 1 * b ^ 2 := mul_le_mul_of_nonneg_right a3 (sq_nonneg b)
    _ ≤ b := by simpa using b2b
  have hfrac : 0 ≤ (a + 2 * b - 3 * (a ^ 3 * b ^ 2)) / (a ^ 3 * b ^ 2) :=
    div_nonneg (by linarith only [hab_a, hab_b]) (mul_nonneg (pow_nonneg ha.1.le _) (sq_nonneg b))
  have hid :
      (b ^ 2)⁻¹ - 3 * b ^ 2 -
        ((a ^ 2)⁻¹ - 3 * a ^ 2 + (-(2 / a ^ 3) - 6 * a) * (b - a)) =
        (b - a) ^ 2 * ((a + 2 * b - 3 * (a ^ 3 * b ^ 2)) / (a ^ 3 * b ^ 2)) := by
    field_simp [ha.1.ne', hb.1.ne']
    ring
  exact sub_nonneg.mp (hid ▸ mul_nonneg (sq_nonneg (b - a)) hfrac)

private theorem convex_of_support (f slope : ℝ → ℝ)
    (hsupport : ∀ {a b : ℝ}, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 →
      f a + slope a * (b - a) ≤ f b) : ConvexOn ℝ (Ioo 0 1) f := by
  refine ⟨convex_Ioo .., ?_⟩
  intro a ha b hb p q hp hq hpq
  let w := p * a + q * b
  have hw : w ∈ Ioo (0 : ℝ) 1 := (convex_Ioo 0 1) ha hb hp hq hpq
  have hA := mul_le_mul_of_nonneg_left (hsupport hw ha) hp
  have hB := mul_le_mul_of_nonneg_left (hsupport hw hb) hq
  change f w ≤ p * f a + q * f b
  calc
    _ = p * (f w + slope w * (a - w)) + q * (f w + slope w * (b - w)) := by
      have hw_eq : p * a + q * b = w := rfl
      linear_combination -(f w) * hpq - slope w * hw_eq + slope w * w * hpq
    _ ≤ _ := add_le_add hA hB

private theorem inverse_residual_tangent {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    a⁻¹ - a ^ 2 + (-(1 / a ^ 2) - 2 * a) * (b - a) ≤ b⁻¹ - b ^ 2 := by
  have hden : 0 < a ^ 2 * b := mul_pos (sq_pos_of_pos ha.1) hb.1
  have ha2 : a ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ha.1.le ha.2.le 2
  have hden1 : a ^ 2 * b ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right ha2 hb.1.le, hb.2]
  have hfac : 0 ≤ 1 / (a ^ 2 * b) - 1 :=
    sub_nonneg.mpr ((le_div_iff₀ hden).mpr (by simpa using hden1))
  have hid : b⁻¹ - b ^ 2 - (a⁻¹ - a ^ 2 + (-(1 / a ^ 2) - 2 * a) * (b - a)) =
      (b - a) ^ 2 * (1 / (a ^ 2 * b) - 1) := by
    field_simp [ha.1.ne', hb.1.ne']
    ring
  exact sub_nonneg.mp (hid ▸ mul_nonneg (sq_nonneg _) hfac)

private theorem convex_inverse_residual :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun a => a⁻¹ - a ^ 2) :=
  convex_of_support _ (fun a => -(1 / a ^ 2) - 2 * a) (fun ha hb => inverse_residual_tangent ha hb)

private theorem convex_reflected_inverse_residual :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun a => (1 - a)⁻¹ - (1 - a) ^ 2) := by
  apply convex_of_support _ (fun a => -(-(1 / (1 - a) ^ 2) - 2 * (1 - a)))
  intro a b ha hb
  have ha' : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : 1 - b ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  convert inverse_residual_tangent ha' hb' using 1
  ring

private theorem normalizedCost_residual_convex {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ConvexOn ℝ (Ioo 0 1) (fun x => normalizedCost t x - (5 - t / 4) * x ^ 2) := by
  let u (x : ℝ) := -Real.log x
  let v (x : ℝ) := -Real.log (1 - x)
  let w (x : ℝ) := -Real.log (1 - t * x) / 2
  have hu : ConvexOn ℝ (Ioo 0 1) u := strictConvex_negLog.convexOn
  have hv : ConvexOn ℝ (Ioo 0 1) v := by
    simpa only [v, neg_one_mul, sub_eq_add_neg] using
      convex_negLog_affine 1 (-1) (fun x hx => by linarith [hx.2])
  have hbase (x : ℝ) (hx : x ∈ Ioo 0 1) : 0 < 1 - t * x :=
    sub_pos.mpr ((mul_le_of_le_one_left hx.1.le ht.2).trans_lt hx.2)
  have hw : ConvexOn ℝ (Ioo 0 1) w := by
    have h := convex_negLog_affine 1 (-t) (fun x hx => by
      simpa only [sub_eq_add_neg, neg_mul] using hbase x hx)
    convert h.smul (c := 1 / 2) (by norm_num) using 1
    ext x
    simp only [w, smul_eq_mul, neg_mul, sub_eq_add_neg]
    ring
  have hp := hu.add hu
  have hA : ConvexOn ℝ (Ioo 0 1) fun x => (1 - t / 4) * (x⁻¹ - x ^ 2) :=
    convex_inverse_residual.smul (by linarith [ht.2])
  have hB : ConvexOn ℝ (Ioo 0 1) fun x => t * Real.exp ((u + u + w) x) :=
    (convex_exp_convex (hp.add hw)).smul ht.1.le
  have hC : ConvexOn ℝ (Ioo 0 1) fun x => (1 - t) * Real.exp ((u + u + v + w) x) :=
    (convex_exp_convex ((hp.add hv).add hw)).smul (sub_nonneg.mpr ht.2)
  have hbaseTerm : ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun x => (x ^ 2)⁻¹ - 3 * x ^ 2) :=
    convex_of_support _ (fun a => -(2 / a ^ 3) - 6 * a)
      (fun ha hb => reciprocal_residual_tangent ha hb)
  have haffine : ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun x => 1 - 2 * x) := by
    refine ⟨convex_Ioo .., ?_⟩
    intro a ha b hb p q hp hq hpq
    simp only [smul_eq_mul]
    linarith only [hpq]
  have H := ((((hbaseTerm.add hA).add convex_reflected_inverse_residual).add hB).add hC).add haffine
  apply H.congr
  intro x hx
  have hs : 0 < Real.sqrt (1 - t * x) := Real.sqrt_pos.2 (hbase x hx)
  have hh : Real.exp (w x) = (Real.sqrt (1 - t * x))⁻¹ := by
    have h : -(Real.log (1 - t * x)) / 2 = -(Real.log (1 - t * x) * (1 / 2)) := by ring
    dsimp only [w]
    rw [h, Real.exp_neg, ← Real.rpow_def_of_pos (hbase x hx), Real.sqrt_eq_rpow]
  dsimp only [Pi.add_apply]
  simp only [Real.exp_add, u, v, Real.exp_neg, Real.exp_log hx.1,
    Real.exp_log (sub_pos.mpr hx.2), hh]
  unfold normalizedCost
  let s := Real.sqrt (1 - t * x)
  change (x ^ 2)⁻¹ - 3 * x ^ 2 + (1 - t / 4) * (x⁻¹ - x ^ 2) +
    ((1 - x)⁻¹ - (1 - x) ^ 2) +
    t * (x⁻¹ * x⁻¹ * s⁻¹) + (1 - t) * (x⁻¹ * x⁻¹ * (1 - x)⁻¹ * s⁻¹) + (1 - 2 * x) =
      (1 + s) / (x ^ 2 * (1 - x)) - t / (4 * x) - (5 - t / 4) * x ^ 2
  have hss : s ^ 2 = 1 - t * x := Real.sq_sqrt (hbase x hx).le
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne', hs.ne']
  have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  linear_combination -4 * s⁻¹ * hss + 4 * s * hinv


private theorem normalizedCost_strongConvex {t : ℝ} (ht : t ∈ Ioc 0 1) :
    StrongConvexOn (Ioo (0 : ℝ) 1) (2 * (5 - t / 4)) (normalizedCost t) := by
  rw [strongConvexOn_iff_convex]
  simpa only [Real.norm_eq_abs, sq_abs, show 2 * (5 - t / 4) / 2 = 5 - t / 4 by ring] using
    normalizedCost_residual_convex ht

theorem normalizedCost_strictConvex {t : ℝ} (ht : t ∈ Ioc 0 1) :
    StrictConvexOn ℝ (Ioo 0 1) (normalizedCost t) :=
  (normalizedCost_strongConvex ht).strictConvexOn (by linarith [ht.2])

def legalRatios : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1}

private theorem samplingCost_normalize {t x : ℝ} (ht : t ∈ Ioc 0 1) (hx : x ∈ Ioo 0 1) :
    threeDesignCost t x 1 = (8 - 2 * t) * normalizedCost t x + t ^ 2 / 2 := by
  unfold threeDesignCost normalizedCost
  rw [three_anchored_inverse_norm ht hx.1 hx.2 le_rfl]
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

theorem normalize_minimizer {t x : ℝ} (ht : t ∈ Ioc 0 1) (hx : x ∈ Ioo 0 1)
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

private theorem quadratic_gap_at_isMinOn {f : ℝ → ℝ} {s : Set ℝ} {a b c : ℝ}
    (hconv : StrongConvexOn s (2 * c) f) (ha : a ∈ s) (hb : b ∈ s)
    (hmin : IsMinOn f s a) : f a + c * (b - a) ^ 2 ≤ f b := by
  let d := c * (b - a) ^ 2
  let g := f b - f a
  change f a + d ≤ f b
  by_contra! h
  have hgd : g < d := by dsimp [g]; linarith only [h]
  have hg : 0 ≤ g := sub_nonneg.mpr (hmin hb)
  have hd : 0 < d := hg.trans_lt hgd
  let q := (d - g) / (2 * d)
  have hq : 0 < q := div_pos (sub_pos.mpr hgd) (by positivity)
  have hqd : q * d = (d - g) / 2 := by
    dsimp [q]
    field_simp [hd.ne']
  have hq1 : q ≤ 1 := by
    simpa [div_self hd.ne'] using (show q ≤ d / d from (le_div_iff₀ hd).mpr
      (by linarith only [hqd, hg, hd]))
  have hpq : 1 - q + q = 1 := by ring
  have hp : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hz := hconv.1 ha hb hp hq.le hpq
  have hm : f a ≤ f ((1 - q) * a + q * b) := hmin hz
  have hc := hconv.2 ha hb hp hq.le hpq
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, show 2 * c / 2 = c by ring] at hc
  have hsq : (a - b) ^ 2 = (b - a) ^ 2 := by ring
  rw [hsq] at hc
  have hbound : q * ((1 - q) * d) ≤ q * g := by
    have heq : (1 - q) * q * (c * (b - a) ^ 2) = q * ((1 - q) * d) := by dsimp [d]; ring
    rw [heq] at hc
    dsimp [g]
    linarith only [hm, hc]
  have hdle := le_of_mul_le_mul_left hbound hq
  have hsplit : (1 - q) * d = d - q * d := by ring
  linarith only [hdle, hqd, hgd, hsplit]

private theorem normalizedCost_gap {t a b : ℝ} (ht : t ∈ Ioc 0 1)
    (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hmin : IsMinOn (normalizedCost t) (Ioo 0 1) a) :
    normalizedCost t a + (5 - t / 4) * (b - a) ^ 2 ≤ normalizedCost t b := by
  exact quadratic_gap_at_isMinOn (normalizedCost_strongConvex ht) ha hb hmin

private theorem threeDesignCost_scale_compare {t x y : ℝ} (ht : t ∈ Ioc 0 1)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    threeDesignCost t (x / y) 1 ≤ y ^ 3 * threeDesignCost t x y := by
  have hy0 : 0 < y := hx.trans hxy
  have hz : x / y ∈ Ioo 0 1 := ⟨div_pos hx hy0, (div_lt_one hy0).2 hxy⟩
  have htyle : t * y ≤ t := mul_le_of_le_one_right ht.1.le hy
  have hty : t * y ∈ Ioc 0 1 := ⟨mul_pos ht.1 hy0, htyle.trans ht.2⟩
  rw [threeDesignCost_unit ht hz, threeDesignCost_eq ht hx hxy hy, mul_comm (y ^ 3),
    div_mul_cancel₀ _ (pow_ne_zero _ hy0.ne')]
  exact (threeUnitCost_strictAnti_scale hz).antitoneOn hty ht htyle

private theorem three_design_quadratic_gap {t a x y : ℝ} (ht : t ∈ Ioc 0 1)
    (ha : a ∈ Ioo 0 1)
    (hmin : IsMinOn (fun z : ℝ × ℝ => threeDesignCost t z.1 z.2) legalRatios (a, 1))
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    threeDesignCost t a 1 + (5 - t / 4) * (8 - 2 * t) * (x / y - a) ^ 2 ≤
      y ^ 3 * threeDesignCost t x y := by
  have hy0 : 0 < y := hx.trans hxy
  have hz : x / y ∈ Ioo 0 1 := ⟨div_pos hx hy0, (div_lt_one hy0).2 hxy⟩
  have hgap := normalizedCost_gap ht ha hz (normalize_minimizer ht ha hmin)
  have hA : 0 ≤ 8 - 2 * t := by linarith [ht.2]
  have hscaled := mul_le_mul_of_nonneg_left hgap hA
  apply le_trans _ (threeDesignCost_scale_compare ht hx hxy hy)
  rw [samplingCost_normalize ht ha, samplingCost_normalize ht hz]
  linarith only [hscaled]

set_option maxHeartbeats 400000 in
/-- The cost of any legal design controls the squared error in its inner-to-outer ratio. -/
theorem three_design_unique_quadratic_gap {t : ℝ} (ht : t ∈ Ioc 0 1) :
    let cost (z : ℝ × ℝ) := threeDesignCost t z.1 z.2
    ∃ a ∈ Ioo (2 / 3 : ℝ) 1,
      (∀ z : ℝ × ℝ, z ∈ legalRatios ∧ IsMinOn cost legalRatios z ↔ z = (a, 1)) ∧
      ∀ x y : ℝ, 0 < x → x < y → y ≤ 1 →
        cost (a, 1) + (5 - t / 4) * (8 - 2 * t) * (x / y - a) ^ 2 ≤ y ^ 3 * cost (x, y) := by
  have hu := (three_anchored_unique_optimum ht).2
  change ∃! z, z ∈ legalRatios ∧
    IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios z at hu
  obtain ⟨⟨a, b⟩, ⟨hlegal, hmin⟩, hunique⟩ := hu
  obtain ⟨hb, haLower⟩ := (optimal_three_anchored_ratios ht).2 (a, b) hlegal hmin
  change b = 1 at hb
  subst b
  have ha : a ∈ Ioo 0 1 := ⟨hlegal.1, hlegal.2.1⟩
  refine ⟨a, ⟨haLower, ha.2⟩, fun z => ⟨fun hz => hunique z hz, ?_⟩, ?_⟩
  · rintro rfl
    exact ⟨hlegal, hmin⟩
  · intro x y hx hxy hy
    exact three_design_quadratic_gap ht ha hmin hx hxy hy

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
