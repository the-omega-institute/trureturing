/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedVanishingAnchor
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedVanishingAnchor
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Real]
   utility: none
   digest: The vanishing-anchor optimizer and value obey uniform cubic-balance estimates. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor

open Set
open scoped Matrix.Norms.Operator

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost weightedCost_eq_scalar)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability (triplePositiveFactor)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)

attribute [local irreducible] weightedCost

private noncomputable def pole (t : ℝ) : ℝ := 8 - 2 * t
private noncomputable def baseline (t : ℝ) : ℝ := 4 * (1 + Real.sqrt (1 - t))
private noncomputable def outerSlope (t : ℝ) : ℝ := baseline t * (1 - t / 4)

private noncomputable def anchorNumerator (t x : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - t * x)) / 2 - t * x / 4

private noncomputable def anchorCoefficient (t x : ℝ) : ℝ :=
  (pole t * anchorNumerator t x - x ^ 2 * (8 - 2 * t * x) * anchorNumerator t 1) / (1 - x)

private theorem slice_cost {α γ t x : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    weightedCost α 0 γ t x 1 =
      γ * (baseline t + outerSlope t * x / (1 - x)) + α * (anchorCoefficient t x / x ^ 2) := by
  rw [weightedCost_eq_scalar hα le_rfl hγ ht hx.1 hx.2 le_rfl]
  change ((8 - 2 * (t * 1)) * ((α + 0) * triplePositiveFactor t x - α * t / (4 * x)) +
    (8 - 2 * (t * x)) * ((γ - α) * triplePositiveFactor t 1 + α * t / (4 * 1))) / (1 - x) = _
  unfold triplePositiveFactor outerSlope baseline anchorCoefficient anchorNumerator pole
  norm_num
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private theorem coefficient_nonneg {t x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ anchorCoefficient t x := by
  have h : 0 ≤ weightedCost 1 0 0 t x 1 := by
    unfold weightedCost
    exact mul_nonneg Real.pi_pos.le (mul_nonneg (pow_nonneg ht.1.le 3) (norm_nonneg _))
  rw [slice_cost zero_le_one le_rfl ht hx, zero_mul, one_mul, zero_add] at h
  simpa only [zero_mul] using (le_div_iff₀ (sq_pos_of_pos hx.1)).mp h

private theorem root_bounds {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    1 - t * x ≤ Real.sqrt (1 - t * x) ∧ Real.sqrt (1 - t * x) ≤ 1 := by
  have htx₀ := mul_nonneg ht.1 hx.1
  have htx₁ : t * x ≤ 1 := (mul_le_of_le_one_right ht.1 hx.2).trans ht.2
  have hz : 0 ≤ 1 - t * x := sub_nonneg.mpr htx₁
  have hs : Real.sqrt (1 - t * x) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - t * x ≤ 1 by linarith)
  have hsq := Real.sq_sqrt hz
  exact ⟨by nlinarith only [hsq, mul_nonneg (Real.sqrt_nonneg (1 - t * x)) (sub_nonneg.mpr hs)], hs⟩

private theorem anchorNumerator_bounds {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    1 - 3 * x / 4 ≤ anchorNumerator t x ∧ anchorNumerator t x ≤ 1 := by
  obtain ⟨hl, hu⟩ := root_bounds ht hx
  have ht₁ : t * x ≤ x := mul_le_of_le_one_left hx.1 ht.2
  dsimp [anchorNumerator]
  constructor <;> linarith [mul_nonneg ht.1 hx.1]

private theorem parameter_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    6 ≤ pole t ∧ pole t ≤ 8 ∧ 3 ≤ outerSlope t ∧ outerSlope t ≤ 8 := by
  obtain ⟨_, hs⟩ := root_bounds ht (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hs₁ : Real.sqrt (1 - t) ≤ 1 := by simpa using hs
  have hs₀ := Real.sqrt_nonneg (1 - t)
  have hb₀ : 4 ≤ baseline t := by unfold baseline; linarith
  have hb₁ : baseline t ≤ 8 := by unfold baseline; linarith
  have hc₀ : 3 / 4 ≤ 1 - t / 4 := by linarith [ht.2]
  have hc₁ : 1 - t / 4 ≤ 1 := by linarith [ht.1]
  refine ⟨by unfold pole; linarith [ht.2], by unfold pole; linarith [ht.1], ?_, ?_⟩
  · unfold outerSlope
    nlinarith only [mul_le_mul hb₀ hc₀ (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by linarith)]
  · unfold outerSlope
    exact (mul_le_of_le_one_right (by linarith) hc₁).trans hb₁

private theorem coefficient_error {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : |anchorCoefficient t x - pole t| ≤ 36 * x := by
  have hx₁ : x ≤ 1 := hx.2.trans (by norm_num)
  have hden : 0 < 1 - x := by linarith [hx.2]
  obtain ⟨hA₀, hA₁, _, _⟩ := parameter_bounds ht
  obtain ⟨hl, hu⟩ := anchorNumerator_bounds ht ⟨hx.1, hx₁⟩
  have hp : |anchorNumerator t x - 1| ≤ 3 * x / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hP₀, hP₁⟩ := anchorNumerator_bounds ht (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hp₀ : 0 ≤ anchorNumerator t 1 := by linarith
  have htx₀ := mul_nonneg ht.1 hx.1
  have htx₁ : t * x ≤ 1 := (mul_le_of_le_one_right ht.1 hx₁).trans ht.2
  have hw₀ : 0 ≤ 8 - 2 * t * x := by linarith
  have hw₁ : 8 - 2 * t * x ≤ 8 := by linarith
  have hprod : (8 - 2 * t * x) * anchorNumerator t 1 ≤ 8 :=
    (mul_le_of_le_one_right hw₀ hP₁).trans hw₁
  have hid : anchorCoefficient t x - pole t =
      (pole t * (anchorNumerator t x - 1) + pole t * x -
        x ^ 2 * (8 - 2 * t * x) * anchorNumerator t 1) / (1 - x) := by
    unfold anchorCoefficient
    field_simp [hden.ne']
    ring
  rw [hid, abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  have hm₁ : |pole t * (anchorNumerator t x - 1)| ≤ 6 * x := by
    rw [abs_mul, abs_of_nonneg (by linarith [hA₀] : 0 ≤ pole t)]
    have h := mul_le_mul hA₁ hp (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)
    linarith
  have hm₂ : |pole t * x| ≤ 8 * x := by
    rw [abs_of_nonneg (mul_nonneg (by linarith [hA₀]) hx.1)]
    exact mul_le_mul_of_nonneg_right hA₁ hx.1
  have hm₃ : |x ^ 2 * (8 - 2 * t * x) * anchorNumerator t 1| ≤ 8 * x ^ 2 := by
    rw [abs_of_nonneg (by positivity), mul_assoc, mul_comm 8]
    exact mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
  have hsum := abs_sub_le (pole t * (anchorNumerator t x - 1) + pole t * x) 0
    (x ^ 2 * (8 - 2 * t * x) * anchorNumerator t 1)
  rw [sub_zero, zero_sub, abs_neg] at hsum
  have hs := abs_add_le (pole t * (anchorNumerator t x - 1)) (pole t * x)
  have hx₂ := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  nlinarith only [hsum, hs, hm₁, hm₂, hm₃, hx₂]

private noncomputable def scaledCost (t η u : ℝ) : ℝ :=
  anchorCoefficient t (η * u) / u ^ 2 + outerSlope t * u / (1 - η * u)

private noncomputable def leadingCost (t u : ℝ) : ℝ :=
  pole t / u ^ 2 + outerSlope t * u

private theorem scaled_cost_eq {γ η t u : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hu : 0 < u)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hx : η * u < 1) :
    (weightedCost (γ * η ^ 3) 0 γ t (η * u) 1 / γ - baseline t) / η =
      scaledCost t η u := by
  have hp := mul_pos hη hu
  rw [slice_cost (by positivity) hγ.le ht ⟨hp, hx⟩]
  unfold scaledCost
  field_simp [hγ.ne', hη.ne', hu.ne', (sub_pos.mpr hx).ne']
  ring

private theorem slope_excess_lower {t η u : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hη : 0 < η) (hu : 0 < u) (hx : η * u < 1) :
    3 * u ≤ scaledCost t η u := by
  have hp := mul_pos hη hu
  obtain ⟨_, _, hB, _⟩ := parameter_bounds (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2⟩)
  have hA : 0 ≤ anchorCoefficient t (η * u) / u ^ 2 :=
    div_nonneg (coefficient_nonneg ht ⟨hp, hx⟩) (sq_nonneg _)
  have hl : 3 * u ≤ outerSlope t * u / (1 - η * u) := by
    apply (le_div_iff₀ (sub_pos.mpr hx)).2
    calc
      _ ≤ (3 * u) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hB hu.le
  unfold scaledCost
  linarith

private theorem scaled_trial {t η : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hη : 0 < η)
    (hη' : η ≤ 1 / 2) : scaledCost t η 1 ≤ 42 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  obtain ⟨_, hA, _, hB⟩ := parameter_bounds ht'
  have hU := (abs_le.mp (coefficient_error ht' ⟨hη.le, hη'⟩)).2
  have hden : 0 < 1 - η := by linarith
  have hU' : anchorCoefficient t η ≤ 26 := by linarith
  have hB' : outerSlope t / (1 - η) ≤ 16 := by
    apply (div_le_iff₀ hden).2
    linarith
  simp only [scaledCost, mul_one, one_pow, div_one]
  linarith

private theorem scaled_bounds {t η u : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 168) (hu : 0 < u) (hx : η * u < 1)
    (hmin : scaledCost t η u ≤ scaledCost t η 1) : u ∈ Icc (1 / 4 : ℝ) 14 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hupper := hmin.trans (scaled_trial ht hη (hη'.trans (by norm_num)))
  have hU₁ : u ≤ 14 := by linarith [slope_excess_lower ht hη hu hx]
  have hηu : η * u ≤ 1 / 12 := by
    calc
      _ ≤ (1 / 168 : ℝ) * 14 := mul_le_mul hη' hU₁ hu.le (by norm_num)
      _ = _ := by norm_num
  have hUerr := (abs_le.mp (coefficient_error ht' ⟨(mul_pos hη hu).le,
    hηu.trans (by norm_num)⟩)).1
  obtain ⟨hA, _, hB, _⟩ := parameter_bounds ht'
  have hU₀ : 3 ≤ anchorCoefficient t (η * u) := by linarith
  have houter : 0 ≤ outerSlope t * u / (1 - η * u) :=
    div_nonneg (mul_nonneg (by linarith) hu.le) (sub_nonneg.mpr hx.le)
  have hlower : 3 / u ^ 2 ≤ scaledCost t η u := by
    have hl := div_le_div_of_nonneg_right hU₀ (sq_nonneg u)
    unfold scaledCost
    linarith
  refine ⟨?_, hU₁⟩
  by_contra! hu'
  have hup := (div_le_iff₀ (sq_pos_of_pos hu)).mp (hlower.trans hupper)
  have hs := (sq_le_sq₀ hu.le (by norm_num : (0 : ℝ) ≤ 1 / 4)).2 hu'.le
  linarith

private theorem scaled_error {t η u : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 168) (hu : u ∈ Icc (1 / 4 : ℝ) 14) :
    |scaledCost t η u - leadingCost t u| ≤ 3280 * η := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hupos : 0 < u := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hu.1
  have hηu : η * u ≤ 1 / 2 := by
    calc
      _ ≤ (1 / 168 : ℝ) * 14 := mul_le_mul hη' hu.2 hupos.le (by norm_num)
      _ ≤ _ := by norm_num
  have hden : 0 < 1 - η * u := by linarith
  obtain ⟨_, _, hB₀, hB₁⟩ := parameter_bounds ht'
  have hA : |(anchorCoefficient t (η * u) - pole t) / u ^ 2| ≤ 144 * η := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hupos)]
    apply (div_le_iff₀ (sq_pos_of_pos hupos)).2
    have h := coefficient_error ht' ⟨(mul_pos hη hupos).le, hηu⟩
    have hmul := mul_le_mul_of_nonneg_left hu.1 (mul_nonneg hη.le hupos.le)
    nlinarith only [h, hmul]
  have hB : |outerSlope t * (η * u ^ 2) / (1 - η * u)| ≤ 3136 * η := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) (by positivity)) hden.le)]
    apply (div_le_iff₀ hden).2
    have hu₂ : u ^ 2 ≤ 196 := by
      have h := (sq_le_sq₀ hupos.le (by norm_num : (0 : ℝ) ≤ 14)).2 hu.2
      norm_num at h
      exact h
    have hb := mul_le_mul hB₁ (mul_le_mul_of_nonneg_left hu₂ hη.le)
      (by positivity : 0 ≤ η * u ^ 2) (by norm_num : (0 : ℝ) ≤ 8)
    have hr := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - η * u by linarith)
      (by positivity : 0 ≤ 3136 * η)
    nlinarith only [hb, hr]
  have heq : scaledCost t η u - leadingCost t u =
      (anchorCoefficient t (η * u) - pole t) / u ^ 2 +
        outerSlope t * (η * u ^ 2) / (1 - η * u) := by
    unfold scaledCost leadingCost
    field_simp [hupos.ne', hden.ne']
    ring
  rw [heq]
  linarith only [hA, hB, abs_add_le ((anchorCoefficient t (η * u) - pole t) / u ^ 2)
    (outerSlope t * (η * u ^ 2) / (1 - η * u))]

private noncomputable def cubeBalance (t : ℝ) : ℝ :=
  (4 / (1 + Real.sqrt (1 - t))) ^ ((1 : ℝ) / 3)

private theorem cubeBalance_spec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cubeBalance t ∈ Icc (1 : ℝ) 2 ∧
      pole t = outerSlope t * cubeBalance t ^ 3 / 2 := by
  let s := Real.sqrt (1 - t)
  let v := 4 / (1 + s)
  let r := cubeBalance t
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : s ≤ 1 := by
    obtain ⟨_, h⟩ := root_bounds ht (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    simpa [s] using h
  have hv : 0 < v := by dsimp [v]; positivity
  have hr : 0 < r := Real.rpow_pos_of_pos hv _
  have hc : r ^ 3 = v := by
    change (v ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = v
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    norm_num
  have hv₀ : 1 ≤ v := (le_div_iff₀ (by positivity : 0 < 1 + s)).2 (by linarith)
  have hv₁ : v ≤ 8 := (div_le_iff₀ (by positivity : 0 < 1 + s)).2 (by linarith)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra! hl
    have h := pow_lt_pow_left₀ hl hr.le (show 3 ≠ 0 by decide)
    rw [hc] at h
    norm_num at h
    linarith
  · by_contra! hl
    have h := pow_lt_pow_left₀ hl (show (0 : ℝ) ≤ 2 by norm_num) (show 3 ≠ 0 by decide)
    rw [hc] at h
    norm_num at h
    linarith
  · change pole t = outerSlope t * r ^ 3 / 2
    rw [hc]
    unfold pole outerSlope baseline
    dsimp [v, s]
    field_simp [show 1 + Real.sqrt (1 - t) ≠ 0 by positivity]
    ring

private theorem leading_gap {t u : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hu : u ∈ Icc (1 / 4 : ℝ) 14) :
    (3 / 14 : ℝ) * (u - cubeBalance t) ^ 2 ≤
      leadingCost t u - (3 / 2 : ℝ) * outerSlope t * cubeBalance t := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  obtain ⟨hr, hA⟩ := cubeBalance_spec ht'
  obtain ⟨_, _, hB, _⟩ := parameter_bounds ht'
  have hupos : 0 < u := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hu.1
  let r := cubeBalance t
  have hfactor : 3 / 14 ≤ outerSlope t * (2 * u + r) / (2 * u ^ 2) := by
    apply (le_div_iff₀ (show 0 < 2 * u ^ 2 by positivity)).2
    have h₁ := mul_le_mul_of_nonneg_left hu.2 hupos.le
    have h₂ := mul_le_mul_of_nonneg_right hB (show 0 ≤ 2 * u by positivity)
    have h₃ := mul_nonneg (show 0 ≤ outerSlope t by linarith) (show 0 ≤ r by linarith [hr.1])
    nlinarith only [h₁, h₂, h₃]
  have hid : leadingCost t u - (3 / 2 : ℝ) * outerSlope t * r =
      (outerSlope t * (2 * u + r) / (2 * u ^ 2)) * (u - r) ^ 2 := by
    unfold leadingCost
    rw [hA]
    dsimp only [r]
    field_simp [hupos.ne']
    ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)

private theorem leading_at_balance {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    leadingCost t (cubeBalance t) = (3 / 2 : ℝ) * outerSlope t * cubeBalance t := by
  obtain ⟨hr, hA⟩ := cubeBalance_spec ⟨ht.1.le, ht.2⟩
  have hr₀ : 0 < cubeBalance t := zero_lt_one.trans_le hr.1
  unfold leadingCost
  rw [hA]
  field_simp [hr₀.ne']
  ring

private theorem scaled_minimum {t η u : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 168) (hu : 0 < u) (hx : η * u < 1)
    (hmin : ∀ v : ℝ, 0 < v → η * v < 1 → scaledCost t η u ≤ scaledCost t η v) :
    (u - cubeBalance t) ^ 2 ≤ 31000 * η ∧
      |scaledCost t η u - (3 / 2 : ℝ) * outerSlope t * cubeBalance t| ≤ 3280 * η := by
  have htrial := hmin 1 zero_lt_one (by linarith)
  have hub := scaled_bounds ht hη hη' hu hx htrial
  obtain ⟨hr, _⟩ := cubeBalance_spec (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2⟩)
  let r := cubeBalance t
  have hr₀ : 0 < r := zero_lt_one.trans_le hr.1
  have hrb : r ∈ Icc (1 / 4 : ℝ) 14 := ⟨(by norm_num : (1 / 4 : ℝ) ≤ 1).trans hr.1,
    hr.2.trans (by norm_num)⟩
  have hηr : η * r < 1 := by
    have hmul := mul_le_mul hη' hr.2 hr₀.le (by norm_num : (0 : ℝ) ≤ 1 / 168)
    linarith
  have hminr := hmin r hr₀ hηr
  obtain ⟨hu₀, hu₁⟩ := abs_le.mp (scaled_error ht hη hη' hub)
  obtain ⟨_, hr₁⟩ := abs_le.mp (scaled_error ht hη hη' hrb)
  have hrel := leading_gap ht hub
  have hval := leading_at_balance ht
  change leadingCost t r = _ at hval
  change (3 / 14 : ℝ) * (u - r) ^ 2 ≤ leadingCost t u - _ at hrel
  have hsq := sq_nonneg (u - r)
  constructor
  · linarith only [hrel, hu₀, hr₁, hminr, hval, hη]
  · apply abs_le.mpr
    constructor <;> linarith only [hrel, hu₀, hr₁, hminr, hval, hsq]

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance (weighted_zero_inner_transition)

/-- Uniform quantitative estimates for the optimal ratio and value as the anchor tolerance vanishes. -/
theorem weighted_vanishing_anchor_estimates {γ η t : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hη' : η ≤ 1 / 168)
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    let r := (4 / (1 + Real.sqrt (1 - t))) ^ ((1 : ℝ) / 3)
    let L := 4 * (1 + Real.sqrt (1 - t))
    let B := L * (1 - t / 4)
    let cost := fun z : ℝ × ℝ => weightedCost (γ * η ^ 3) 0 γ t z.1 z.2
    ∀ z ∈ legalRatios, IsMinOn cost legalRatios z →
      z.2 = 1 ∧ (z.1 / η - r) ^ 2 ≤ 31000 * η ∧
        |(cost z / γ - L) / η - (3 / 2 : ℝ) * B * r| ≤ 3280 * η := by
  dsimp only
  intro z hz hm
  have hη₁ : η ≤ 1 := hη'.trans (by norm_num)
  have hα := mul_pos hγ (pow_pos hη 3)
  have hαγ : γ * η ^ 3 ≤ γ := mul_le_of_le_one_right hγ.le (pow_le_one₀ hη.le hη₁)
  obtain ⟨z₁, _, hz₁, _, _, hcap⟩ := weighted_zero_inner_transition hα hγ
  have hz₁y := hz₁.mpr hαγ
  have hzy := hcap t ht z ⟨hz, hm⟩
  rw [hz₁y, min_eq_left ht.2] at hzy
  have hy : z.2 = 1 := by
    exact (mul_left_cancel₀ ht.1.ne' (hzy.trans (mul_one t).symm))
  let u := z.1 / η
  have hu : 0 < u := div_pos hz.1 hη
  have hu_eq : η * u = z.1 := by dsimp [u]; exact mul_div_cancel₀ _ hη.ne'
  have hx : η * u < 1 := by rw [hu_eq, ← hy]; exact hz.2.1
  have hmin (v : ℝ) (hv : 0 < v) (hvx : η * v < 1) : scaledCost t η u ≤ scaledCost t η v := by
    have htrial : (η * v, (1 : ℝ)) ∈ legalRatios := ⟨mul_pos hη hv, hvx, le_rfl⟩
    have hc := hm htrial
    change weightedCost (γ * η ^ 3) 0 γ t z.1 z.2 ≤
      weightedCost (γ * η ^ 3) 0 γ t (η * v) 1 at hc
    rw [hy] at hc
    have hc' := div_le_div_of_nonneg_right
      (sub_le_sub_right (div_le_div_of_nonneg_right hc hγ.le) (baseline t)) hη.le
    rw [← scaled_cost_eq hγ hη hu ht hx, ← scaled_cost_eq hγ hη hv ht hvx, hu_eq]
    exact hc'
  obtain ⟨h₁, h₂⟩ := scaled_minimum ht hη hη' hu hx hmin
  refine ⟨hy, h₁, ?_⟩
  rwa [← scaled_cost_eq hγ hη hu ht hx, hu_eq, ← hy] at h₂

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor
