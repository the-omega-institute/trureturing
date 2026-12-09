/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedMovingScalePenalty
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedMovingScalePenalty
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.LocalExtr.Basic]
   utility: none
   digest: Joint value difference for the weighted design near the moving scale cap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAttainedValue

/-! Physical depths identify the scaled feasible triangle with a capped unit-scale triangle. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty

open Set
open AnchoredSamplingWeightedOuter (weightedCost weightedCost_eq_scalar)
open AnchoredSamplingWeightedTransition (weighted_outer_unique_transition)
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingStability (triplePositiveFactor)

private theorem weightedCost_scale_normalization {α β γ t x v : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1)
    (hx : 0 < x) (hxv : x < v) (hv : v ≤ 1) :
    weightedCost α β γ t x v = t ^ 3 * weightedCost α β γ 1 (t * x) (t * v) := by
  have hv₀ := hx.trans hxv
  have htx := mul_pos ht.1 hx
  have htxv := mul_lt_mul_of_pos_left hxv ht.1
  have htv : t * v ≤ 1 := (mul_le_mul_of_nonneg_left hv ht.1.le).trans_eq
    (mul_one t) |>.trans ht.2
  have hfactor {z : ℝ} (hz : 0 < z) :
      triplePositiveFactor t z = t ^ 2 * triplePositiveFactor 1 (t * z) := by
    unfold triplePositiveFactor
    simp only [one_mul]
    field_simp [ht.1.ne', hz.ne']
  rw [weightedCost_eq_scalar hα hβ hγ ht hx hxv hv,
    weightedCost_eq_scalar hα hβ hγ ⟨zero_lt_one, le_rfl⟩ htx htxv htv]
  change
    ((8 - 2 * (t * v)) * ((α + β) * triplePositiveFactor t x - α * t / (4 * x)) +
      (8 - 2 * (t * x)) * ((γ - α) * triplePositiveFactor t v + α * t / (4 * v))) /
        (v - x) =
      t ^ 3 *
        (((8 - 2 * (1 * (t * v))) *
          ((α + β) * triplePositiveFactor 1 (t * x) - α * 1 / (4 * (t * x))) +
          (8 - 2 * (1 * (t * x))) *
          ((γ - α) * triplePositiveFactor 1 (t * v) + α * 1 / (4 * (t * v)))) /
            (t * v - t * x))
  simp only [one_mul, mul_one]
  rw [hfactor hx, hfactor hv₀, ← mul_sub]
  field_simp [ht.1.ne', hx.ne', hv₀.ne', (sub_pos.mpr hxv).ne']

private def cappedPhysicalRatios (t : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ t}

private theorem physical_minimum_of_scaled {α β γ t : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ legalRatios)
    (hmin : IsMinOn (fun p : ℝ × ℝ => weightedCost α β γ t p.1 p.2) legalRatios z) :
    let w := (t * z.1, t * z.2)
    w ∈ cappedPhysicalRatios t ∧ IsMinOn
      (fun p : ℝ × ℝ => weightedCost α β γ 1 p.1 p.2) (cappedPhysicalRatios t) w := by
  dsimp only
  refine ⟨⟨mul_pos ht.1 hz.1, mul_lt_mul_of_pos_left hz.2.1 ht.1, ?_⟩, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hz.2.2 ht.1.le
  · intro p hp
    have hpt : (p.1 / t, p.2 / t) ∈ legalRatios :=
      ⟨div_pos hp.1 ht.1, div_lt_div_of_pos_right hp.2.1 ht.1, (div_le_one ht.1).2 hp.2.2⟩
    have h := hmin hpt
    change weightedCost α β γ t z.1 z.2 ≤ weightedCost α β γ t (p.1 / t) (p.2 / t) at h
    rw [weightedCost_scale_normalization hα hβ hγ ht hz.1 hz.2.1 hz.2.2,
      weightedCost_scale_normalization hα hβ hγ ht hpt.1 hpt.2.1 hpt.2.2,
      mul_div_cancel₀ _ ht.1.ne', mul_div_cancel₀ _ ht.1.ne'] at h
    exact le_of_mul_le_mul_left h (pow_pos ht.1 3)

private theorem optimal_root_with_cap {α β γ t : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1)
    {z₁ z : ℝ × ℝ}
    (h₁ : z₁ ∈ legalRatios ∧ IsMinOn
      (fun p : ℝ × ℝ => weightedCost α β γ 1 p.1 p.2) legalRatios z₁)
    (h : z ∈ legalRatios ∧ IsMinOn
      (fun p : ℝ × ℝ => weightedCost α β γ t p.1 p.2) legalRatios z) :
    √(1 - t * z.2) = max (√(1 - t)) (√(1 - z₁.2)) := by
  obtain ⟨w, hw, hu, hc⟩ := weighted_outer_unique_transition hα hβ hγ
  have ht₁ : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have he : w = z₁ := (hu 1 ht₁).unique hw h₁
  rw [hc t ht z h, he]
  rcases le_total t z₁.2 with hle | hle
  · rw [min_eq_left hle, max_eq_left (Real.sqrt_le_sqrt (sub_le_sub_left hle 1))]
  · rw [min_eq_right hle, max_eq_right (Real.sqrt_le_sqrt (sub_le_sub_left hle 1))]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty
