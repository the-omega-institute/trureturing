/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.SpecificFunctions.Basic]
   utility: none
   digest: Prove uniqueness of the three-point anchored Nyman optimum at each positive scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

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

theorem samplingCost_normalize {t x : ℝ} (ht : t ∈ Ioc 0 1) (hx : x ∈ Ioo 0 1) :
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

-- Clear the positive denominator 4u⁶r⁴ in the endpoint second derivative,
-- with u = √(1 - r). The four interval identities below use nonnegative
-- Bernstein coefficients after multiplying by a common positive denominator.
private def endpointCurvaturePolynomial (u : ℝ) : ℝ :=
  8 + 3*u - 32*u^2 - 14*u^3 + 48*u^4 + 35*u^5 - 514*u^6
    + 2050*u^8 - 3072*u^10 + 2048*u^12 - 512*u^14

private lemma endpointPolynomial_nonneg_on_1 {u : ℝ} (ha : 0 ≤ u) (hb : u ≤ (1 / 2)) :
    0 ≤ endpointCurvaturePolynomial u := by
  have hl : 0 ≤ u - 0 := sub_nonneg.mpr ha
  have hr : 0 ≤ (1 / 2) - u := sub_nonneg.mpr hb
  have hp : 0 ≤ 1 * endpointCurvaturePolynomial u := by
    calc _ ≤
      131072 * (u - 0)^0 * ((1 / 2) - u)^14 +
      1859584 * (u - 0)^1 * ((1 / 2) - u)^13 +
      12115968 * (u - 0)^2 * ((1 / 2) - u)^12 +
      48025600 * (u - 0)^3 * ((1 / 2) - u)^11 +
      129314816 * (u - 0)^4 * ((1 / 2) - u)^10 +
      250074624 * (u - 0)^5 * ((1 / 2) - u)^9 +
      357868544 * (u - 0)^6 * ((1 / 2) - u)^8 +
      384231424 * (u - 0)^7 * ((1 / 2) - u)^7 +
      309698688 * (u - 0)^8 * ((1 / 2) - u)^6 +
      185042688 * (u - 0)^9 * ((1 / 2) - u)^5 +
      79720320 * (u - 0)^10 * ((1 / 2) - u)^4 +
      23634432 * (u - 0)^11 * ((1 / 2) - u)^3 +
      4470656 * (u - 0)^12 * ((1 / 2) - u)^2 +
      473344 * (u - 0)^13 * ((1 / 2) - u)^1 +
      21120 * (u - 0)^14 * ((1 / 2) - u)^0
          := by positivity
      _ = 1 * endpointCurvaturePolynomial u := by unfold endpointCurvaturePolynomial; ring
  exact nonneg_of_mul_nonneg_right hp (by norm_num)

private lemma endpointPolynomial_nonneg_on_2 {u : ℝ} (ha : (1 / 2) ≤ u) (hb : u ≤ (5 / 8)) :
    0 ≤ endpointCurvaturePolynomial u := by
  have hl : 0 ≤ u - (1 / 2) := sub_nonneg.mpr ha
  have hr : 0 ≤ (5 / 8) - u := sub_nonneg.mpr hb
  have hp : 0 ≤ 1 * endpointCurvaturePolynomial u := by
    calc _ ≤
      5669356830720 * (u - (1 / 2))^0 * ((5 / 8) - u)^14 +
      67448166416384 * (u - (1 / 2))^1 * ((5 / 8) - u)^13 +
      364926191271936 * (u - (1 / 2))^2 * ((5 / 8) - u)^12 +
      1185075966246912 * (u - (1 / 2))^3 * ((5 / 8) - u)^11 +
      2566453681192960 * (u - (1 / 2))^4 * ((5 / 8) - u)^10 +
      3893643001724928 * (u - (1 / 2))^5 * ((5 / 8) - u)^9 +
      4232103705182208 * (u - (1 / 2))^6 * ((5 / 8) - u)^8 +
      3322775091544064 * (u - (1 / 2))^7 * ((5 / 8) - u)^7 +
      1900533458141184 * (u - (1 / 2))^8 * ((5 / 8) - u)^6 +
      830750330978304 * (u - (1 / 2))^9 * ((5 / 8) - u)^5 +
      326380767543296 * (u - (1 / 2))^10 * ((5 / 8) - u)^4 +
      137495742382080 * (u - (1 / 2))^11 * ((5 / 8) - u)^3 +
      52904673189888 * (u - (1 / 2))^12 * ((5 / 8) - u)^2 +
      13271579152384 * (u - (1 / 2))^13 * ((5 / 8) - u)^1 +
      1488045092352 * (u - (1 / 2))^14 * ((5 / 8) - u)^0
          := by positivity
      _ = 1 * endpointCurvaturePolynomial u := by unfold endpointCurvaturePolynomial; ring
  exact nonneg_of_mul_nonneg_right hp (by norm_num)

private lemma endpointPolynomial_nonneg_on_3 {u : ℝ} (ha : (5 / 8) ≤ u) (hb : u ≤ (3 / 4)) :
    0 ≤ endpointCurvaturePolynomial u := by
  have hl : 0 ≤ u - (5 / 8) := sub_nonneg.mpr ha
  have hr : 0 ≤ (3 / 4) - u := sub_nonneg.mpr hb
  have hp : 0 ≤ 1 * endpointCurvaturePolynomial u := by
    calc _ ≤
      1488045092352 * (u - (5 / 8))^0 * ((3 / 4) - u)^14 +
      28393683433472 * (u - (5 / 8))^1 * ((3 / 4) - u)^13 +
      249492028844032 * (u - (5 / 8))^2 * ((3 / 4) - u)^12 +
      1324671027560448 * (u - (5 / 8))^3 * ((3 / 4) - u)^11 +
      4735465255723008 * (u - (5 / 8))^4 * ((3 / 4) - u)^10 +
      12063281803198464 * (u - (5 / 8))^5 * ((3 / 4) - u)^9 +
      22619843955425280 * (u - (5 / 8))^6 * ((3 / 4) - u)^8 +
      31776115024986112 * (u - (5 / 8))^7 * ((3 / 4) - u)^7 +
      33667486538399744 * (u - (5 / 8))^8 * ((3 / 4) - u)^6 +
      26817570028388352 * (u - (5 / 8))^9 * ((3 / 4) - u)^5 +
      15831139779870720 * (u - (5 / 8))^10 * ((3 / 4) - u)^4 +
      6724566185410560 * (u - (5 / 8))^11 * ((3 / 4) - u)^3 +
      1944983080796160 * (u - (5 / 8))^12 * ((3 / 4) - u)^2 +
      343196399828992 * (u - (5 / 8))^13 * ((3 / 4) - u)^1 +
      27895468654592 * (u - (5 / 8))^14 * ((3 / 4) - u)^0
          := by positivity
      _ = 1 * endpointCurvaturePolynomial u := by unfold endpointCurvaturePolynomial; ring
  exact nonneg_of_mul_nonneg_right hp (by norm_num)

private lemma endpointPolynomial_nonneg_on_4 {u : ℝ} (ha : (3 / 4) ≤ u) (hb : u ≤ 1) :
    0 ≤ endpointCurvaturePolynomial u := by
  have hl : 0 ≤ u - (3 / 4) := sub_nonneg.mpr ha
  have hr : 0 ≤ 1 - u := sub_nonneg.mpr hb
  have hp : 0 ≤ 1 * endpointCurvaturePolynomial u := by
    calc _ ≤
      1702604288 * (u - (3 / 4))^0 * (1 - u)^14 +
      29615288320 * (u - (3 / 4))^1 * (1 - u)^13 +
      235412717568 * (u - (3 / 4))^2 * (1 - u)^12 +
      1134640791552 * (u - (3 / 4))^3 * (1 - u)^11 +
      3708487458816 * (u - (3 / 4))^4 * (1 - u)^10 +
      8704634437632 * (u - (3 / 4))^5 * (1 - u)^9 +
      15148854812672 * (u - (3 / 4))^6 * (1 - u)^8 +
      19881524985856 * (u - (3 / 4))^7 * (1 - u)^7 +
      19799158161408 * (u - (3 / 4))^8 * (1 - u)^6 +
      14910180556800 * (u - (3 / 4))^9 * (1 - u)^5 +
      8371408207872 * (u - (3 / 4))^10 * (1 - u)^4 +
      3403526701056 * (u - (3 / 4))^11 * (1 - u)^3 +
      948617347072 * (u - (3 / 4))^12 * (1 - u)^2 +
      162403450880 * (u - (3 / 4))^13 * (1 - u)^1 +
      12884901888 * (u - (3 / 4))^14 * (1 - u)^0
          := by positivity
      _ = 1 * endpointCurvaturePolynomial u := by unfold endpointCurvaturePolynomial; ring
  exact nonneg_of_mul_nonneg_right hp (by norm_num)

private lemma endpointPolynomial_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ endpointCurvaturePolynomial u := by
  rcases le_or_gt u (1/2) with h | h
  · exact endpointPolynomial_nonneg_on_1 hu.1 h
  rcases le_or_gt u (5/8) with k | k
  · exact endpointPolynomial_nonneg_on_2 h.le k
  rcases le_or_gt u (3/4) with l | l
  · exact endpointPolynomial_nonneg_on_3 k.le l
  exact endpointPolynomial_nonneg_on_4 l.le hu.2

def endpointResidual (x : ℝ) : ℝ := normalizedCost 1 x - 64 * x^2

def endpointFirstDerivative (x : ℝ) : ℝ :=
  (-(2 * (x⁻¹)^3)) * (((1-x)⁻¹) + (Real.sqrt (1-x))⁻¹)
    + (x⁻¹)^2 * (((1-x)⁻¹)^2 + (Real.sqrt (1-x))⁻¹ ^ 3 / 2)
    + (x⁻¹)^2 / 4 - 128 * x

def endpointSecondDerivative (x : ℝ) : ℝ :=
  6 * (x⁻¹)^4 * (((1-x)⁻¹) + (Real.sqrt (1-x))⁻¹)
    - 4 * (x⁻¹)^3 * (((1-x)⁻¹)^2 + (Real.sqrt (1-x))⁻¹ ^ 3 / 2)
    + (x⁻¹)^2 * (2 * ((1-x)⁻¹)^3 + 3 * (Real.sqrt (1-x))⁻¹ ^ 5 / 4)
    - (x⁻¹)^3 / 2 - 128

lemma reciprocal_derivatives_at {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => r⁻¹) (-(x⁻¹)^2) x ∧
    HasDerivAt (fun r : ℝ => (1-r)⁻¹) (((1-x)⁻¹)^2) x ∧
    HasDerivAt (fun r : ℝ => (Real.sqrt (1-r))⁻¹) ((Real.sqrt (1-x))⁻¹ ^ 3 / 2) x := by
  have hid : HasDerivAt (fun r : ℝ => r) 1 x := hasDerivAt_id x
  have ha : HasDerivAt (fun r : ℝ => 1-r) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hid
  have h₁ := hx.1.ne'
  have h₂ := (sub_pos.mpr hx.2).ne'
  have hs := (Real.sqrt_pos.2 (sub_pos.mpr hx.2)).ne'
  refine ⟨?_, ?_, ?_⟩
  · convert hid.inv h₁ using 1
    simp [inv_pow, div_eq_mul_inv]
  · convert ha.inv h₂ using 1
    simp [inv_pow]
  · convert (ha.sqrt h₂).inv hs using 1
    field_simp [hs]

lemma hasDerivAt_endpointResidual {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt endpointResidual (endpointFirstDerivative x) x := by
  rcases reciprocal_derivatives_at hx with ⟨hi, hj, hs⟩
  have hd := (((hi.pow 2).mul (hj.add hs)).sub (hi.div_const (4 : ℝ))).sub
    (((hasDerivAt_id x).pow 2).const_mul (64 : ℝ))
  have heq : EqOn endpointResidual
      (fun r : ℝ => (r⁻¹)^2 * ((1-r)⁻¹ + (Real.sqrt (1-r))⁻¹) - r⁻¹ / 4 - 64 * r^2)
      (Ioo 0 1) := by
    intro r hr
    have h₁ := (show 0 < r from hr.1).ne'
    have h₂ := (sub_pos.mpr hr.2).ne'
    have h₃ := (Real.sqrt_pos.2 (sub_pos.mpr hr.2)).ne'
    unfold endpointResidual normalizedCost
    have hsq := Real.sq_sqrt (sub_pos.mpr hr.2).le
    simp only [one_mul]
    field_simp [h₁,h₂,h₃]
    linear_combination 4 * hsq
  have hres := hd.congr_of_eventuallyEq (f₁ := endpointResidual) (by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with r hr
    exact heq hr)
  convert hres using 1
  unfold endpointFirstDerivative
  simp only [id, Pi.pow_apply, Pi.add_apply, Nat.cast_ofNat]
  ring

lemma hasDerivAt_endpointFirstDerivative {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt endpointFirstDerivative (endpointSecondDerivative x) x := by
  rcases reciprocal_derivatives_at hx with ⟨hi, hj, hs⟩
  have hd₁ := ((hi.pow 3).const_mul (-2 : ℝ)).mul (hj.add hs)
  have hd₂ := (hi.pow 2).mul ((hj.pow 2).add ((hs.pow 3).div_const (2 : ℝ)))
  have hd₃ := (hi.pow 2).div_const (4 : ℝ)
  have hd₄ := (hasDerivAt_id x).const_mul (128 : ℝ)
  convert (((hd₁.add hd₂).add hd₃).sub hd₄) using 1
  · ext r
    unfold endpointFirstDerivative
    simp only [id, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
    ring
  · unfold endpointSecondDerivative
    simp only [Pi.pow_apply, Pi.add_apply, Nat.cast_ofNat]
    ring

private lemma endpointSecondDerivative_nonneg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ endpointSecondDerivative x := by
  let u := Real.sqrt (1-x)
  have h1 : 0 < x := hx.1
  have hu : 0 < u := Real.sqrt_pos.2 (sub_pos.mpr hx.2)
  have husq : u^2 = 1-x := Real.sq_sqrt (sub_pos.mpr hx.2).le
  have hu1 : u ≤ 1 := by nlinarith
  have hcert := endpointPolynomial_nonneg ⟨hu.le, hu1⟩
  have hmul : 4 * u^6 * x^4 * endpointSecondDerivative x = endpointCurvaturePolynomial u := by
    unfold endpointSecondDerivative endpointCurvaturePolynomial
    change 4 * u^6 * x^4 *
      (6 * x⁻¹^4 * ((1-x)⁻¹ + u⁻¹) -
      4 * x⁻¹^3 * ((1-x)⁻¹^2 + u⁻¹^3 / 2) +
      x⁻¹^2 * (2 * (1-x)⁻¹^3 + 3 * u⁻¹^5 / 4) - x⁻¹^3 / 2 - 128) = _
    rw [← husq]
    field_simp [hu.ne', h1.ne']
    have hx_eq : x = 1-u^2 := by linarith
    rw [hx_eq]
    ring
  exact nonneg_of_mul_nonneg_right (hmul.symm ▸ hcert) (by positivity)

private lemma endpointConvex : ConvexOn ℝ (Ioo (0 : ℝ) 1) endpointResidual := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := endpointFirstDerivative) (f'' := endpointSecondDerivative) (convex_Ioo ..)
  · exact fun x hx => (hasDerivAt_endpointResidual hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hasDerivAt_endpointResidual (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx => (hasDerivAt_endpointFirstDerivative (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx => endpointSecondDerivative_nonneg (interior_subset hx)

private lemma negLogConcave {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioo (0 : ℝ) 1) f)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun r => -Real.log (f r)) := by
  have hsub : f '' Ioo (0 : ℝ) 1 ⊆ Ioi 0 := by
    rintro _ ⟨r, hr, rfl⟩
    exact hpos r hr
  have hlog : ConvexOn ℝ (f '' Ioo (0 : ℝ) 1) (fun r => -Real.log r) := by
    apply strictConcaveOn_log_Ioi.concaveOn.neg.subset hsub
    exact hf.1.isPreconnected.image f (hf.continuousOn isOpen_Ioo) |>.convex
  exact hlog.comp_concaveOn hf fun _ ha _ hb hab =>
    neg_le_neg (Real.strictMonoOn_log.monotoneOn (hsub ha) (hsub hb) hab)

private lemma sqrtConcave (t : ℝ) (ht : t ≤ 1) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun r => Real.sqrt (1-t*r)) := by
  let affine : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap 1 (1-t)
  have has (r : ℝ) : affine r = 1-t*r := by
    dsimp only [affine]
    rw [AffineMap.lineMap_apply_ring']
    ring
  have h := Real.strictConcaveOn_sqrt.concaveOn.comp_affineMap affine
  have hsub : Ioo (0 : ℝ) 1 ⊆ affine ⁻¹' Ici 0 := by
    intro r hr
    change 0 ≤ affine r
    rw [has]
    exact sub_nonneg.mpr ((mul_le_of_le_one_left hr.1.le ht).trans hr.2.le)
  exact (h.subset hsub (convex_Ioo ..)).congr (fun r _ => by simp [has])

private lemma radicand_pos (t : ℝ) (ht : t ≤ 1) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < 1 - t*r := sub_pos.mpr ((mul_le_of_le_one_left hr.1.le ht).trans_lt hr.2)

/-- Rationalize the difference between normalized costs at two scales. -/
lemma normalizedCost_sub_scale_eq {t s r : ℝ} (ht : t ≤ 1) (hs : s ≤ 1)
    (hr : r ∈ Ioo 0 1) :
    normalizedCost t r - normalizedCost s r =
      (s - t) * (r⁻¹ * (1 - r)⁻¹ * (Real.sqrt (1 - t * r) + Real.sqrt (1 - s * r))⁻¹) +
        (s - t) / 4 * r⁻¹ := by
  let p := Real.sqrt (1 - t * r)
  let q := Real.sqrt (1 - s * r)
  have hp := radicand_pos t ht hr
  have hq := radicand_pos s hs hr
  have hsum : 0 < p + q := add_pos (Real.sqrt_pos.2 hp) (Real.sqrt_pos.2 hq)
  have hpq : p ^ 2 = 1 - t * r := Real.sq_sqrt hp.le
  have hqq : q ^ 2 = 1 - s * r := Real.sq_sqrt hq.le
  unfold normalizedCost
  symm
  change (s - t) * (r⁻¹ * (1 - r)⁻¹ * (p + q)⁻¹) + (s - t) / 4 * r⁻¹ =
    (1 + p) / (r ^ 2 * (1 - r)) - t / (4 * r) -
      ((1 + q) / (r ^ 2 * (1 - r)) - s / (4 * r))
  field_simp [hr.1.ne', (sub_pos.mpr hr.2).ne', hsum.ne']
  linear_combination -4 * hpq + 4 * hqq

private lemma normalizedCost_sub_endpoint_eq {t r : ℝ} (ht : t ≤ 1)
    (hr : r ∈ Ioo 0 1) :
    normalizedCost t r - normalizedCost 1 r =
      (1 - t) * (r⁻¹ * (1 - r)⁻¹ * (Real.sqrt (1 - t * r) + Real.sqrt (1 - r))⁻¹) +
        (1 - t) / 4 * r⁻¹ := by
  simpa only [one_mul] using normalizedCost_sub_scale_eq ht le_rfl hr

/-- The cost at the smaller scale exceeds the cost at the larger scale by a convex function of the legal ratio. -/
lemma normalizedCost_sub_scale_convex {t s : ℝ} (ht : t ≤ s) (hs : s ≤ 1) :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun r => normalizedCost t r - normalizedCost s r) := by
  let p (r : ℝ) := Real.sqrt (1-t*r)
  let q (r : ℝ) := Real.sqrt (1-s*r)
  have hq : ConcaveOn ℝ (Ioo (0 : ℝ) 1) q := sqrtConcave s hs
  have hp : ConcaveOn ℝ (Ioo (0 : ℝ) 1) p := sqrtConcave t (ht.trans hs)
  have hadd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < p r + q r :=
    add_pos (Real.sqrt_pos.2 (radicand_pos t (ht.trans hs) hr)) (Real.sqrt_pos.2 (radicand_pos s hs hr))
  have hA : ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun r => -Real.log r) :=
    negLogConcave (concaveOn_id (convex_Ioo ..)) (fun _ hr => hr.1)
  have hB : ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun r => -Real.log (1-r)) :=
    negLogConcave ((concaveOn_const (c := (1 : ℝ)) (convex_Ioo ..)).sub
      (convexOn_id (convex_Ioo ..))) (fun _ hr => sub_pos.mpr hr.2)
  have hC := negLogConcave (hp.add hq) hadd
  let f (r : ℝ) := -Real.log r + -Real.log (1-r) + -Real.log (p r + q r)
  have hf : ConvexOn ℝ (Ioo (0 : ℝ) 1) f := (hA.add hB).add hC
  have hx := convex_exp_convex hf
  have hi := convex_exp_convex hA
  have h := (hx.smul (c := s-t) (sub_nonneg.mpr ht)).add
    (hi.smul (c := (s-t)/4) (by positivity))
  apply h.congr
  intro r hr
  simp only [Pi.add_apply, smul_eq_mul, f, Real.exp_add, Real.exp_neg,
    Real.exp_log hr.1, Real.exp_log (sub_pos.mpr hr.2), Real.exp_log (hadd r hr)]
  exact (normalizedCost_sub_scale_eq (ht.trans hs) hs hr).symm

private theorem normalizedCost_strongConvex_uniform {t : ℝ} (ht : t ≤ 1) :
    StrongConvexOn (Ioo (0 : ℝ) 1) 128 (normalizedCost t) := by
  rw [strongConvexOn_iff_convex]
  apply ((normalizedCost_sub_scale_convex ht le_rfl).add endpointConvex).congr
  intro r hr
  unfold endpointResidual
  simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- At fixed inner-to-outer ratio, taking full depth lowers the cost scaled by the cube of the outer ratio. -/
theorem threeDesignCost_scale_compare {t x y : ℝ} (ht : t ∈ Ioc 0 1)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    threeDesignCost t (x / y) 1 ≤ y ^ 3 * threeDesignCost t x y := by
  have hy0 : 0 < y := hx.trans hxy
  have hz : x / y ∈ Ioo 0 1 := ⟨div_pos hx hy0, (div_lt_one hy0).2 hxy⟩
  have htyle : t * y ≤ t := mul_le_of_le_one_right ht.1.le hy
  have hty : t * y ∈ Ioc 0 1 := ⟨mul_pos ht.1 hy0, htyle.trans ht.2⟩
  rw [threeDesignCost_unit ht hz, threeDesignCost_eq ht hx hxy hy, mul_comm (y ^ 3),
    div_mul_cancel₀ _ (pow_ne_zero _ hy0.ne')]
  exact (threeUnitCost_strictAnti_scale hz).antitoneOn hty ht htyle

private theorem three_design_quadratic_gap {t a x y c : ℝ} (ht : t ∈ Ioc 0 1)
    (hconv : StrongConvexOn (Ioo (0 : ℝ) 1) (2 * c) (normalizedCost t))
    (ha : a ∈ Ioo 0 1)
    (hmin : IsMinOn (fun z : ℝ × ℝ => threeDesignCost t z.1 z.2) legalRatios (a, 1))
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    threeDesignCost t a 1 + c * (8 - 2 * t) * (x / y - a) ^ 2 ≤
      y ^ 3 * threeDesignCost t x y := by
  have hy0 : 0 < y := hx.trans hxy
  have hz : x / y ∈ Ioo 0 1 := ⟨div_pos hx hy0, (div_lt_one hy0).2 hxy⟩
  have hgap := quadratic_gap_at_isMinOn hconv ha hz (normalize_minimizer ht ha hmin)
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
    exact three_design_quadratic_gap ht (normalizedCost_strongConvex ht) ha hmin hx hxy hy

/-- A scale-uniform quadratic cost gap for the original three anchored readings. -/
theorem three_design_uniform_quadratic_gap {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    let cost (z : ℝ × ℝ) := threeDesignCost t z.1 z.2
    ∃ a ∈ Ioo (2 / 3 : ℝ) 1,
      (∀ z : ℝ × ℝ, z ∈ legalRatios ∧ IsMinOn cost legalRatios z ↔ z = (a, 1)) ∧
      ∀ x y : ℝ, 0 < x → x < y → y ≤ 1 →
        cost (a, 1) + 64 * (8 - 2 * t) * (x / y - a) ^ 2 ≤ y ^ 3 * cost (x, y) := by
  obtain ⟨a, ha, hu, _⟩ := three_design_unique_quadratic_gap ht
  refine ⟨a, ha, hu, ?_⟩
  have ha0 : a ∈ Ioo 0 1 := ⟨by linarith [ha.1], ha.2⟩
  have hconv : StrongConvexOn (Ioo (0 : ℝ) 1) (2 * 64) (normalizedCost t) := by
    simpa only [show (2 : ℝ) * 64 = 128 by norm_num] using normalizedCost_strongConvex_uniform ht.2
  intro x y hx hxy hy
  exact three_design_quadratic_gap ht hconv ha0 ((hu (a, 1)).2 rfl).2 hx hxy hy

/-- An explicit legal endpoint design rules out the normalized shape modulus 69. -/
theorem endpoint_coefficient_69_fails :
    let cost (z : ℝ × ℝ) := threeDesignCost 1 z.1 z.2
    ∃ a ∈ Ioo (2 / 3 : ℝ) 1,
      (∀ z : ℝ × ℝ, z ∈ legalRatios ∧ IsMinOn cost legalRatios z ↔ z = (a, 1)) ∧
      ∃ r ∈ Ioo (0 : ℝ) 1, cost (r, 1) < cost (a, 1) + 69 * (8 - 2 * 1) * (r - a) ^ 2 := by
  have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  obtain ⟨a, ha, hu, _⟩ := three_design_uniform_quadratic_gap ht
  have ha0 : a ∈ Ioo 0 1 := ⟨by linarith [ha.1], ha.2⟩
  have hmin := normalize_minimizer ht ha0 ((hu (a, 1)).2 rfl).2
  let v : ℝ := 1491 / 2116
  let r : ℝ := 369 / 625
  have hv : v ∈ Ioo (0 : ℝ) 1 := by norm_num [v]
  have hr : r ∈ Ioo (0 : ℝ) 1 := by norm_num [r]
  have hrv : r < v := by norm_num [r, v]
  have hvroot : Real.sqrt (1 - v) = 25 / 46 := by
    rw [show 1 - v = (25/46 : ℝ)^2 by norm_num [v], Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25/46)]
  have hrroot : Real.sqrt (1 - r) = 16 / 25 := by
    rw [show 1 - r = (16/25 : ℝ)^2 by norm_num [r], Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16/25)]
  let d := endpointFirstDerivative v + 128 * v
  have hd : HasDerivAt (normalizedCost 1) d v := by
    have h := (hasDerivAt_endpointResidual hv).fun_add (((hasDerivAt_id v).pow 2).const_mul (64 : ℝ))
    convert h using 1
    · ext x
      change normalizedCost 1 x = normalizedCost 1 x - 64 * x ^ 2 + 64 * x ^ 2
      ring
    · change endpointFirstDerivative v + 128 * v = endpointFirstDerivative v + 64 * (2 * v ^ (2-1) * 1)
      norm_num
  have hdneg : d < 0 := by
    dsimp [d, endpointFirstDerivative]
    rw [hvroot]
    norm_num [v]
  have hva : v < a := by
    by_contra! h
    rcases h.lt_or_eq with hav | hav
    · have hs := (normalizedCost_strictConvex ht).convexOn.slope_le_of_hasDerivAt ha0 hv hav hd
      rw [slope_def_field] at hs
      have hg : 0 ≤ (normalizedCost 1 v - normalizedCost 1 a) / (v-a) :=
        div_nonneg (sub_nonneg.mpr (hmin hv)) (sub_nonneg.mpr h)
      exact (not_le_of_gt hdneg) (hg.trans hs)
    · have hz := (hmin.isLocalMin (isOpen_Ioo.mem_nhds ha0)).deriv_eq_zero
      rw [hav, hd.deriv] at hz
      exact hdneg.ne hz
  have hs := endpointConvex.le_slope_of_hasDerivAt hv ha0 hva (hasDerivAt_endpointResidual hv)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hva)] at hs
  have hsplit : endpointFirstDerivative v = d - 128 * v := by dsimp [d]; ring
  rw [hsplit] at hs
  unfold endpointResidual at hs
  have hlow : normalizedCost 1 v - d ^ 2 / 256 ≤ normalizedCost 1 a := by
    apply sub_nonpos.mp
    calc
      normalizedCost 1 v - d ^ 2 / 256 - normalizedCost 1 a =
        (d - 128 * v)*(a - v) - (normalizedCost 1 a - 64 * a ^ 2 - (normalizedCost 1 v - 64 * v ^ 2))
          - (8 * (a - v) + d / 16)^2 := by ring
      _ ≤ 0 := sub_nonpos.mpr ((sub_nonpos.mpr hs).trans (sq_nonneg _))
  have hrat : normalizedCost 1 r <
      normalizedCost 1 v - d ^ 2 / 256 + 69 * (v - r)^2 := by
    unfold normalizedCost
    simp only [one_mul]
    dsimp [d, endpointFirstDerivative]
    rw [hrroot, hvroot]
    norm_num [r, v]
  have hdist : (v - r)^2 ≤ (a-r)^2 :=
    (sq_le_sq₀ (sub_nonneg.mpr hrv.le) (sub_nonneg.mpr (hrv.trans hva).le)).mpr (by linarith)
  have hgap : normalizedCost 1 r < normalizedCost 1 a + 69 * (r - a)^2 := by
    calc
      _ < normalizedCost 1 v - d ^ 2 / 256 + 69 * (v - r)^2 := hrat
      _ ≤ normalizedCost 1 a + 69 * (a-r)^2 :=
        add_le_add hlow (mul_le_mul_of_nonneg_left hdist (by norm_num))
      _ = _ := by ring
  refine ⟨a, ha, hu, r, hr, ?_⟩
  change threeDesignCost 1 r 1 < threeDesignCost 1 a 1 + 69 * (8 - 2 * 1) * (r - a)^2
  rw [samplingCost_normalize ht hr, samplingCost_normalize ht ha0]
  calc
    _ < (8 - 2 * 1) * (normalizedCost 1 a + 69 * (r - a)^2) + 1 ^ 2 / 2 :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hgap (by norm_num : (0 : ℝ) < 8 - 2*1)) le_rfl
    _ = _ := by ring


private lemma negLogPair_strongConvex :
    StrongConvexOn (Ioo (0 : ℝ) 1) 8 (fun x => -Real.log x - Real.log (1 - x)) := by
  rw [strongConvexOn_iff_convex]
  have heq : ∀ x : ℝ, -Real.log x - Real.log (1 - x) - 8 / 2 * ‖x‖ ^ 2 =
      -Real.log x - Real.log (1 - x) - 4 * x ^ 2 := by
    intro x
    rw [Real.norm_eq_abs, sq_abs]
    ring
  apply ConvexOn.congr _ (fun x _ => (heq x).symm)
  have hderiv {x : ℝ} (hx : x ∈ Ioo 0 1) :
      HasDerivAt (fun x : ℝ => -Real.log x - Real.log (1 - x) - 4 * x ^ 2)
        (-x⁻¹ + (1 - x)⁻¹ - 8 * x) x := by
    have hg : HasDerivAt (fun r : ℝ => 1 - r) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    convert (((Real.hasDerivAt_log hx.1.ne').neg.fun_sub
      ((Real.hasDerivAt_log (sub_pos.mpr hx.2).ne').comp x hg)).fun_sub
      (((hasDerivAt_id x).pow 2).const_mul (4 : ℝ))) using 1
    · ext z
      rfl
    · simp only [id]
      ring
  have hderiv' {x : ℝ} (hx : x ∈ Ioo 0 1) :
      HasDerivAt (fun x : ℝ => -x⁻¹ + (1 - x)⁻¹ - 8 * x)
        ((x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2 - 8) x := by
    rcases reciprocal_derivatives_at hx with ⟨hu, hv, _⟩
    convert (hu.neg.fun_add hv).fun_sub ((hasDerivAt_id x).const_mul (8 : ℝ)) using 1
    · ext r
      simp only [Pi.neg_apply, id]
    · ring
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x : ℝ => -x⁻¹ + (1 - x)⁻¹ - 8 * x)
    (f'' := fun x : ℝ => (x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2 - 8) (convex_Ioo ..)
  · exact fun x hx => (hderiv hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hderiv (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx => (hderiv' (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have hx := interior_subset hx
    have h₁ : 0 < x := hx.1
    have h₂ : 0 < 1 - x := sub_pos.mpr hx.2
    have h :
        (x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2 - 8 =
          ((2 * x - 1) ^ 2 * (1 + 2 * x * (1 - x))) / (x ^ 2 * (1 - x) ^ 2) := by
      field_simp [h₁.ne', h₂.ne']
      ring
    rw [h]
    positivity

-- A lower bound on the exponential transfers the Jensen remainder of its argument.
private lemma strongConvexOn_exp_of_lower_bound {f : ℝ → ℝ} (hf : StrongConvexOn (Ioo (0 : ℝ) 1) 8 f)
    (hl : ∀ x ∈ Ioo 0 1, 2 ≤ Real.exp (f x)) :
    StrongConvexOn (Ioo (0 : ℝ) 1) 16 (fun x => Real.exp (f x)) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy p q hp hq hpq
  let z := p * x + q * y
  let u := p * f x + q * f y
  have hz : z ∈ Ioo 0 1 := hf.1 hx hy hp hq hpq
  have h := hf.2 hx hy hp hq hpq
  change f z ≤ u - p * q * (8 / 2 * ‖x - y‖ ^ 2) at h
  let d := u - f z
  have hnon : 0 ≤ d := by
    dsimp [d]
    have hn : 0 ≤ p * q * (8 / 2 * ‖x - y‖ ^ 2) := by positivity
    linarith
  have hshift : Real.exp u = Real.exp (f z) * Real.exp d := by
    rw [← Real.exp_add]
    congr 1
    dsimp [d]
    ring
  have hshiftLower := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (Real.exp_nonneg (f z))
  rw [← hshift] at hshiftLower
  have hm := mul_le_mul_of_nonneg_right (hl z hz) hnon
  have hj : Real.exp u ≤ p * Real.exp (f x) + q * Real.exp (f y) :=
    convexOn_exp.2 (mem_univ _) (mem_univ _) hp hq hpq
  change Real.exp (f z) ≤ p * Real.exp (f x) + q * Real.exp (f y) - p * q * (16 / 2 * ‖x - y‖ ^ 2)
  dsimp [d] at hm hshiftLower
  linarith only [h, hm, hshiftLower, hj]

private lemma normalizedCost_sub_endpoint_strongConvex {t : ℝ} (ht : t ∈ Icc 0 1) :
    StrongConvexOn (Ioo (0 : ℝ) 1) (16 * (1 - t))
      (fun r => normalizedCost t r - normalizedCost 1 r) := by
  let s (r : ℝ) := Real.sqrt (1 - t * r)
  let q (r : ℝ) := Real.sqrt (1 - r)
  have hq : ConcaveOn ℝ (Ioo (0 : ℝ) 1) q := by simpa [q] using sqrtConcave 1 le_rfl
  have hs : ConcaveOn ℝ (Ioo (0 : ℝ) 1) s := sqrtConcave t ht.2
  have hsum (r : ℝ) (hr : r ∈ Ioo 0 1) : 0 < s r + q r :=
    add_pos (Real.sqrt_pos.2 (radicand_pos t ht.2 hr)) (Real.sqrt_pos.2 (sub_pos.mpr hr.2))
  let f (r : ℝ) := -Real.log r - Real.log (1 - r) + -Real.log (s r + q r)
  have hC := negLogConcave (hs.add hq) hsum
  have hf : StrongConvexOn (Ioo (0 : ℝ) 1) 8 f := by
    have hpair := negLogPair_strongConvex
    rw [strongConvexOn_iff_convex] at hpair ⊢
    apply (hpair.add hC).congr
    intro r hr
    dsimp [f]
    ring
  have hexp {r : ℝ} (hr : r ∈ Ioo 0 1) :
      Real.exp (f r) = r⁻¹ * (1 - r)⁻¹ * (s r + q r)⁻¹ := by
    change Real.exp ((-Real.log r + -Real.log (1 - r)) + -Real.log (s r + q r)) = _
    rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_neg,
      Real.exp_log hr.1, Real.exp_log (sub_pos.mpr hr.2), Real.exp_log (hsum r hr)]
  have hl (r : ℝ) (hr : r ∈ Ioo 0 1) : 2 ≤ Real.exp (f r) := by
    rw [hexp hr, ← mul_inv, ← mul_inv, ← one_div, le_div_iff₀]
    · have hab : r * (1 - r) ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
      have hS : s r ≤ 1 := by
        dsimp [s]
        apply Real.sqrt_le_left (by norm_num) |>.2
        nlinarith [mul_nonneg ht.1 hr.1.le]
      have hQ : q r ≤ 1 := by
        dsimp [q]
        apply Real.sqrt_le_left (by norm_num) |>.2
        linarith [hr.1]
      have hh := mul_le_mul hab (show s r + q r ≤ 2 by linarith) (hsum r hr).le
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith [hh]
    · exact mul_pos (mul_pos hr.1 (sub_pos.mpr hr.2)) (hsum r hr)
  have hex := strongConvexOn_exp_of_lower_bound hf hl
  rw [strongConvexOn_iff_convex] at hex ⊢
  have hA : ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun r => -Real.log r) :=
    negLogConcave (concaveOn_id (convex_Ioo ..)) (fun _ hr => hr.1)
  have hi := convex_exp_convex hA
  have h := (hex.smul (c := 1 - t) (sub_nonneg.mpr ht.2)).add
    (hi.smul (c := (1 - t) / 4) (div_nonneg (sub_nonneg.mpr ht.2) (by norm_num)))
  apply h.congr
  intro r hr
  simp only [Pi.add_apply, smul_eq_mul, hexp hr, Real.exp_neg, Real.exp_log hr.1]
  change (1 - t) * (r⁻¹ * (1 - r)⁻¹ * (s r + q r)⁻¹ - 16 / 2 * ‖r‖ ^ 2) +
      (1 - t) / 4 * r⁻¹ =
    normalizedCost t r - normalizedCost 1 r - 16 * (1 - t) / 2 * ‖r‖ ^ 2
  rw [normalizedCost_sub_endpoint_eq ht.2 hr]
  dsimp [s, q]
  ring

/-- Strengthened quadratic cost gap at every positive scale, in the original three readings. -/
theorem three_design_scale_dependent_quadratic_gap {t : ℝ} (ht : t ∈ Ioc 0 1) :
    let cost (z : ℝ × ℝ) := threeDesignCost t z.1 z.2
    ∃ a ∈ Ioo (2 / 3 : ℝ) 1,
      (∀ z : ℝ × ℝ, z ∈ legalRatios ∧ IsMinOn cost legalRatios z ↔ z = (a, 1)) ∧
      ∀ x y : ℝ, 0 < x → x < y → y ≤ 1 →
        cost (a, 1) + (64 + 8 * (1 - t)) * (8 - 2 * t) * (x / y - a) ^ 2 ≤ y ^ 3 * cost (x, y) := by
  obtain ⟨a, ha, hu, _⟩ := three_design_uniform_quadratic_gap ht
  have ha0 : a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have h := normalizedCost_sub_endpoint_strongConvex (Ioc_subset_Icc_self ht)
  have hbase := normalizedCost_strongConvex_uniform (t := 1) le_rfl
  rw [strongConvexOn_iff_convex] at h hbase
  have hfinal : StrongConvexOn (Ioo (0 : ℝ) 1) (2 * (64 + 8 * (1 - t))) (normalizedCost t) := by
    rw [strongConvexOn_iff_convex]
    exact (h.add hbase).congr (fun r _ => by simp only [Pi.add_apply]; ring)
  refine ⟨a, ha, hu, ?_⟩
  intro x y hx hxy hy
  exact three_design_quadratic_gap ht hfinal ha0 ((hu (a, 1)).2 rfl).2 hx hxy hy

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
