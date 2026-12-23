/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceExpansion
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceExpansion
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Sqrt]
   utility: none
   digest: Fixed total tolerance gives uniform second-order optimizer and value laws across all shares. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExpansion

open Set
open Filter
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weighted_outer_endpoint_criterion)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
  (weighted_zero_inner_transition)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open scoped Matrix.Norms.Operator

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost weightedCost_eq_scalar)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability (triplePositiveFactor)

private def pole (t : ℝ) : ℝ := 8 - 2 * t
private noncomputable def base (t : ℝ) : ℝ := 4 * (1 + Real.sqrt (1 - t))
private noncomputable def outerSlope (t : ℝ) : ℝ := base t * (1 - t / 4)
private noncomputable def numerator (t p x : ℝ) : ℝ :=
  pole t * ((1 + Real.sqrt (1 - t * x)) / 2 - p * t * x / 4) -
    p * x ^ 2 * (8 - 2 * t * x) * ((1 + Real.sqrt (1 - t)) / 2 - t / 4)

private theorem slice_eq {t p q γ x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : 0 ≤ q) (hγ : 0 ≤ γ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    weightedCost (q * p) (q * (1 - p)) γ t x 1 =
      γ * (base t + outerSlope t * x / (1 - x)) + q * numerator t p x / (x ^ 2 * (1 - x)) := by
  rw [weightedCost_eq_scalar (mul_nonneg hq hp.1) (mul_nonneg hq (sub_nonneg.mpr hp.2))
    hγ ht hx.1 hx.2 le_rfl]
  change ((8 - 2 * (t * 1)) *
    ((q * p + q * (1 - p)) * triplePositiveFactor t x - q * p * t / (4 * x)) +
    (8 - 2 * (t * x)) * ((γ - q * p) * triplePositiveFactor t 1 + q * p * t / (4 * 1))) /
    (1 - x) = _
  unfold triplePositiveFactor outerSlope base numerator pole
  norm_num
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private theorem stationary_eq {N : ℝ → ℝ} {η B x n : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hN : HasDerivAt N n x)
    (hmin : IsLocalMin (fun z => B * z / (1 - z) + η ^ 3 * N z / (z ^ 2 * (1 - z))) x) :
    B * x ^ 3 = η ^ 3 * ((2 - 3 * x) * N x - x * (1 - x) * n) := by
  have hx0 := hx.1.ne'
  have hx1 := (sub_pos.mpr hx.2).ne'
  have hz := hasDerivAt_id x
  have hden := (hz.pow 2).mul (hz.const_sub 1)
  have hden0 : x ^ 2 * (1 - x) ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) hx1
  have hform := (((hz.const_mul B).fun_div (hz.const_sub 1) hx1).add
    ((hN.const_mul (η ^ 3)).fun_div hden hden0)).deriv
  change deriv (fun z => B * z / (1 - z) + η ^ 3 * N z / (z ^ 2 * (1 - z))) x =
    (B * 1 * (1 - x) - B * x * -1) / (1 - x) ^ 2 +
    (η ^ 3 * n * (x ^ 2 * (1 - x)) -
       η ^ 3 * N x * ((2 : ℝ) * x ^ (2 - 1) * 1 * (1 - x) + x ^ 2 * -1)) /
       (x ^ 2 * (1 - x)) ^ 2 at hform
  rw [hmin.deriv_eq_zero] at hform
  norm_num only [Nat.cast_ofNat, Nat.reduceSub] at hform
  field_simp [hx0, hx1] at hform
  linear_combination -hform

private theorem numerator_bounds {t p x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    2 ≤ numerator t p x ∧ numerator t p x ≤ 8 := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hp0 := hp.1
  have hp1 := hp.2
  have hx0 := hx.1
  have hx1 := hx.2
  have htx0 := mul_nonneg ht0 hx0
  have htx1 : t * x ≤ 1 / 4 := (mul_le_of_le_one_left hx0 ht1).trans hx1
  have hs0 := Real.sqrt_nonneg (1 - t * x)
  have hs1 : Real.sqrt (1 - t * x) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have ht_s0 := Real.sqrt_nonneg (1 - t)
  have ht_s1 : Real.sqrt (1 - t) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hp_mul0 := mul_nonneg hp0 htx0
  have hp_mul1 : p * (t * x) ≤ 1 / 4 := (mul_le_of_le_one_left htx0 hp1).trans htx1
  have hl : (7 / 16 : ℝ) ≤ (1 + Real.sqrt (1 - t * x)) / 2 - p * t * x / 4 := by
    rw [mul_assoc]
    linarith
  have hu : (1 + Real.sqrt (1 - t * x)) / 2 - p * t * x / 4 ≤ 1 := by
    rw [mul_assoc]
    linarith
  have hA : 6 ≤ pole t := by unfold pole; linarith
  have hA' : pole t ≤ 8 := by unfold pole; linarith
  have hB0 : 0 ≤ (1 + Real.sqrt (1 - t)) / 2 - t / 4 := by linarith
  have hB1 : (1 + Real.sqrt (1 - t)) / 2 - t / 4 ≤ 1 := by linarith
  have hC0 : 0 ≤ 8 - 2 * t * x := by rw [mul_assoc]; linarith
  have hC1 : 8 - 2 * t * x ≤ 8 := by rw [mul_assoc]; linarith
  have hpx0 : 0 ≤ p * x ^ 2 := by positivity
  have hpx1 : p * x ^ 2 ≤ 1 / 16 :=
    (mul_le_of_le_one_left (sq_nonneg x) hp1).trans (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1 / 4 + x by linarith)])
  have hD0 := mul_nonneg (mul_nonneg hpx0 hC0) hB0
  have hD1 : p * x ^ 2 * (8 - 2 * t * x) * ((1 + Real.sqrt (1 - t)) / 2 - t / 4) ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul hpx1 hC1 hC0 (by norm_num)) hB1 hB0 (by norm_num)).trans (by norm_num)
  unfold numerator
  exact ⟨by linarith only [mul_le_mul hA hl (by norm_num) (show 0 ≤ pole t by linarith), hD1],
    by linarith only [mul_le_mul hA' hu (by linarith [hl]) (by norm_num : 0 ≤ (8 : ℝ)), hD0]⟩

private theorem localization {t p η x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hη : 0 < η) (hh : η ≤ 1 / 32) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hN : 0 ≤ numerator t p x)
    (hmin : outerSlope t * x / (1 - x) + η ^ 3 * numerator t p x / (x ^ 2 * (1 - x)) ≤
         outerSlope t * η / (1 - η) + η ^ 3 * numerator t p η / (η ^ 2 * (1 - η))) :
    1 / 4 ≤ x / η ∧ x / η ≤ 8 := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hx0 := hx.1
  have hx1 := hx.2
  have hgap := sub_pos.mpr hx1
  have hgapη : 0 < 1 - η := by linarith
  have hs0 := Real.sqrt_nonneg (1 - t)
  have hs1 : Real.sqrt (1 - t) ≤ 1 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hB0 : 3 ≤ outerSlope t := by
    unfold outerSlope base
    nlinarith [mul_nonneg hs0 (show 0 ≤ 1 - t / 4 by linarith)]
  have hB1 : outerSlope t ≤ 8 := by
    unfold outerSlope base
    nlinarith [mul_nonneg ht0 (show 0 ≤ 1 + Real.sqrt (1 - t) by positivity)]
  have htrial : outerSlope t * η / (1 - η) + η ^ 3 * numerator t p η / (η ^ 2 * (1 - η)) ≤ 22 * η := by
    have hNη := (numerator_bounds ht hp ⟨hη.le, by linarith⟩).2
    have hid : outerSlope t * η / (1 - η) + η ^ 3 * numerator t p η / (η ^ 2 * (1 - η)) =
        η * ((outerSlope t + numerator t p η) / (1 - η)) := by
      field_simp [hgapη.ne', hη.ne']
    rw [hid, mul_comm 22]
    apply mul_le_mul_of_nonneg_left _ hη.le
    exact (div_le_iff₀ hgapη).mpr (by linarith)
  have hm := hmin.trans htrial
  have hpole_nonneg : 0 ≤ η ^ 3 * numerator t p x / (x ^ 2 * (1 - x)) := by positivity
  have hout : outerSlope t * x / (1 - x) ≤ 22 * η := by linarith
  have hout' : 3 * x ≤ outerSlope t * x / (1 - x) := by
    apply (le_div_iff₀ hgap).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hB0) hx0.le, sq_nonneg x]
  have hupper : x ≤ 8 * η := by linarith
  have hquarter : x ≤ 1 / 4 := by linarith
  have hNlow := (numerator_bounds ht hp ⟨hx0.le, hquarter⟩).1
  have houter_nonneg : 0 ≤ outerSlope t * x / (1 - x) := by
    have hB := show 0 ≤ outerSlope t by linarith
    positivity
  have hpole : η ^ 3 * numerator t p x / (x ^ 2 * (1 - x)) ≤ 22 * η := by linarith
  have hbound : 2 * η ^ 3 ≤ 22 * η * x ^ 2 := by
    have hpole' := (div_le_iff₀ (show 0 < x ^ 2 * (1 - x) by positivity)).mp hpole
    calc
      2 * η ^ 3 ≤ η ^ 3 * numerator t p x := by
        rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hNlow (by positivity)
      _ ≤ 22 * η * (x ^ 2 * (1 - x)) := hpole'
      _ ≤ 22 * η * x ^ 2 :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg x) (by linarith)) (by positivity)
  have hbound' : 2 * η ^ 2 ≤ 22 * x ^ 2 := by
    apply le_of_mul_le_mul_left _ hη
    nlinarith only [hbound]
  refine ⟨(le_div_iff₀ hη).mpr ?_, (div_le_iff₀ hη).mpr (by linarith)⟩
  by_contra! hwrong
  have hs : x ^ 2 < (η / 4) ^ 2 := by
    exact sq_lt_sq' (by linarith) (by linarith)
  nlinarith only [hbound', hs, sq_pos_of_pos hη]

private noncomputable def capFactor (t : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - t)) / 2 - t / 4

private noncomputable def linear (t p : ℝ) : ℝ := -(1 + p) * t / 4

private noncomputable def valueRemainder (t p x : ℝ) : ℝ :=
  -pole t * t ^ 2 / (4 * (1 + Real.sqrt (1 - t * x)) ^ 2) -
    p * (8 - 2 * t * x) * capFactor t

private noncomputable def derivRemainder (t p x : ℝ) : ℝ :=
  -pole t * t ^ 2 / (4 * Real.sqrt (1 - t * x) * (1 + Real.sqrt (1 - t * x))) -
    p * (16 - 6 * t * x) * capFactor t

private theorem numerator_expand {t p x : ℝ} (hx : 0 < 1 - t * x) :
    numerator t p x = pole t * (1 + linear t p * x) + x ^ 2 * valueRemainder t p x := by
  have hv := Real.sqrt_nonneg (1 - t * x)
  have hsq := Real.sq_sqrt hx.le
  have hd : 1 + Real.sqrt (1 - t * x) ≠ 0 := by positivity
  have hs : (1 + Real.sqrt (1 - t * x)) / 2 =
      1 - t * x / 4 - (t * x) ^ 2 / (4 * (1 + Real.sqrt (1 - t * x)) ^ 2) := by
    let v := Real.sqrt (1 - t * x)
    change (1 + v) / 2 = 1 - t * x / 4 - (t * x) ^ 2 / (4 * (1 + v) ^ 2)
    have ha : t * x = 1 - v ^ 2 := by dsimp [v]; linarith
    rw [ha]
    have hv0 : 1 + v ≠ 0 := hd
    field_simp [hv0]
    ring
  unfold numerator linear valueRemainder capFactor
  rw [hs]
  ring

private theorem numerator_derivative {t p x : ℝ} (hx : 0 < 1 - t * x) :
    HasDerivAt (numerator t p) (pole t * linear t p + x * derivRemainder t p x) x := by
  have hroot := (Real.hasDerivAt_sqrt hx.ne').comp x ((hasDerivAt_id x).const_mul t |>.const_sub 1)
  have hmain := ((hroot.const_add 1).div_const 2).sub
    (((hasDerivAt_id x).const_mul (p * t)).div_const 4)
  have htail := ((((hasDerivAt_id x).pow 2).const_mul p).mul
    (((hasDerivAt_id x).const_mul (2 * t)).const_sub 8)).mul_const (capFactor t)
  have h := (hmain.const_mul (pole t)).sub htail
  have hv := Real.sqrt_pos.2 hx
  have hd : 1 + Real.sqrt (1 - t * x) ≠ 0 := by positivity
  have hsq := Real.sq_sqrt hx.le
  convert h using 1
  · funext z
    change numerator t p z =
        pole t * ((1 + Real.sqrt (1 - t * z)) / 2 - p * t * z / 4) -
          p * z ^ 2 * (8 - 2 * t * z) * capFactor t
    rfl
  · change pole t * linear t p + x * derivRemainder t p x =
      pole t * (1 / (2 * Real.sqrt (1 - t * x)) * -(t * 1) / 2 - p * t * 1 / 4) -
        (p * ((2 : ℝ) * x ^ (2 - 1) * 1) * (8 - 2 * t * x) + p * x ^ 2 * -(2 * t * 1)) *
          capFactor t
    unfold linear derivRemainder
    norm_num only [Nat.reduceSub]
    field_simp [hv.ne', hd]
    ring_nf
    rw [hsq]
    ring

private theorem ratio_estimates {A B r η u d E F : ℝ}
    (hA : A ∈ Icc 6 8) (hB : B ∈ Icc 3 8) (hr : r ∈ Icc 1 2)
    (hu : u ∈ Icc (1 / 4) 8) (hη : 0 < η) (hη' : η ≤ 1 / 32)
    (hd : d ∈ Icc (-(1 / 2)) 0) (hE : |E| ≤ 10) (hF : |F| ≤ 20)
    (hr3 : B * r ^ 3 = 2 * A)
    (hu3 : B * u ^ 3 = 2 * A + A * (d - 3) * (η * u) +
      (η * u) ^ 2 * ((2 - 3 * (η * u)) * E - (1 - η * u) * F - 2 * A * d)) :
    |u - r| ≤ 5 * η ∧
      |u - r - r ^ 2 * (d - 3) / 6 * η| ≤ 182 * η ^ 2 := by
  let x := η * u
  let K := (2 - 3 * x) * E - (1 - x) * F - 2 * A * d
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have hB0 : 0 < B := lt_of_lt_of_le (by norm_num) hB.1
  have hx0 : 0 ≤ x := mul_nonneg hη.le hu0.le
  have hx1 : x ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hu.2 hη.le).trans (by linarith)
  have hK : |K| ≤ 48 := by
    have h₁ : |(2 - 3 * x) * E| ≤ 20 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 - 3 * x)]
      exact (mul_le_mul (by linarith : 2 - 3 * x ≤ 2) hE (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h₂ : |(1 - x) * F| ≤ 20 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - x)]
      exact (mul_le_mul (by linarith : 1 - x ≤ 1) hF (abs_nonneg _) zero_le_one).trans (by norm_num)
    have h₃ : |2 * A * d| ≤ 8 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hA.1] : 0 ≤ 2 * A)]
      exact (mul_le_mul (by linarith [hA.2] : 2 * A ≤ 16)
        (abs_le.mpr ⟨hd.1, by linarith [hd.2]⟩) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    calc
      |K| ≤ (|(2 - 3 * x) * E| + |(1 - x) * F|) + |2 * A * d| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ 48 := by linarith
  have hD : |A * (d - 3)| ≤ 28 := by
    rw [abs_mul, abs_of_nonneg (by linarith [hA.1] : 0 ≤ A)]
    have hd₀ : |d - 3| ≤ (7 / 2 : ℝ) := abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
    exact (mul_le_mul hA.2 hd₀ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hh : B * (u - r) * (u ^ 2 + u * r + r ^ 2) = A * (d - 3) * x + x ^ 2 * K := by
    dsimp [x, K]
    linear_combination hu3 - hr3
  have hu_diff : |u - r| ≤ 5 * η := by
    have hmag : |B * (u - r) * (u ^ 2 + u * r + r ^ 2)| ≤ 40 * x := by
      rw [hh]
      apply (abs_add_le _ _).trans
      rw [abs_mul (A * (d - 3)) x, abs_of_nonneg hx0,
        abs_mul (x ^ 2) K, abs_of_nonneg (sq_nonneg x)]
      have hlinear := mul_le_mul_of_nonneg_right hD hx0
      have hquadratic := mul_le_mul_of_nonneg_left hK (sq_nonneg x)
      have hsmall := mul_nonneg hx0 (sub_nonneg.mpr hx1)
      nlinarith only [hlinear, hquadratic, hsmall]
    rw [abs_mul, abs_mul, abs_of_nonneg hB0.le,
      abs_of_nonneg (by positivity : 0 ≤ u ^ 2 + u * r + r ^ 2)] at hmag
    have hpol : 3 * u ≤ u ^ 2 + u * r + r ^ 2 := by
      nlinarith only [sq_nonneg (u - r), mul_nonneg hu0.le (sub_nonneg.mpr hr.1)]
    have hweight : 9 * u ≤ B * (u ^ 2 + u * r + r ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hpol hB0.le
      have hB := mul_le_mul_of_nonneg_right hB.1 (show 0 ≤ 3 * u by positivity)
      nlinarith only [h, hB]
    have hcompare := mul_le_mul_of_nonneg_right hweight (abs_nonneg (u - r))
    have hcancel : (9 * |u - r|) * u ≤ (40 * η) * u := by
      dsimp only [x] at hmag
      nlinarith only [hmag, hcompare]
    have h := (mul_le_mul_iff_of_pos_right hu0).mp hcancel
    linarith only [h, hη]
  have hu_upper : u ≤ 9 / 4 := by
    linarith [(abs_le.mp hu_diff).2, hr.2, hη']
  have hrem : |x ^ 2 * K| ≤ 243 * η ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    have hx_upper : x ≤ 9 / 4 * η :=
      (mul_le_mul_of_nonneg_left hu_upper hη.le).trans_eq (mul_comm _ _)
    have hx2 := pow_le_pow_left₀ hx0 hx_upper 2
    exact (mul_le_mul hx2 hK (abs_nonneg _) (sq_nonneg (9 / 4 * η))).trans_eq (by ring)
  have hu_diff2 : |(u - r) ^ 2| ≤ (5 * η) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hu_diff _
  have hcomp : |B * (u + 2 * r)| ≤ 50 := by
    rw [abs_mul, abs_of_nonneg hB0.le, abs_of_nonneg (by positivity : 0 ≤ u + 2 * r)]
    exact (mul_le_mul hB.2 (by linarith [hr.2] : u + 2 * r ≤ 25 / 4)
      (by positivity) (by norm_num)).trans (by norm_num)
  have hk :
      3 * B * r ^ 2 * (u - r - r ^ 2 * (d - 3) / 6 * η) =
        (A * (d - 3) * η) * (u - r) + x ^ 2 * K -
          (B * (u + 2 * r)) * (u - r) ^ 2 := by
    change B * (u - r) * (u ^ 2 + u * r + r ^ 2) =
      A * (d - 3) * (η * u) + x ^ 2 * K at hh
    linear_combination hh + (-(r * (d - 3) * η) / 2) * hr3
  have hcoef : 9 ≤ 3 * B * r ^ 2 := by
    have hr2 : 1 ≤ r ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr.1) (show 0 ≤ r + 1 by linarith)]
    have h := mul_le_mul (show 9 ≤ 3 * B by linarith [hB.1]) hr2 (by norm_num) (by positivity)
    nlinarith only [h]
  have ht1 : |(A * (d - 3) * η) * (u - r)| ≤ 140 * η ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hη.le]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hD hη.le) hu_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht3 : |(B * (u + 2 * r)) * (u - r) ^ 2| ≤ 1250 * η ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hcomp hu_diff2 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  refine ⟨hu_diff, ?_⟩
  have herr : 9 * |u - r - r ^ 2 * (d - 3) / 6 * η| ≤ 1633 * η ^ 2 := calc
    _ ≤ (3 * B * r ^ 2) * |u - r - r ^ 2 * (d - 3) / 6 * η| :=
      mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    _ = |(3 * B * r ^ 2) * (u - r - r ^ 2 * (d - 3) / 6 * η)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * B * r ^ 2)]
    _ ≤ 1633 * η ^ 2 := by
      rw [hk]
      exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by
        linarith only [ht1, hrem, ht3])
  linarith only [herr, sq_nonneg η]

private theorem value_estimate {A B r η u d E : ℝ}
    (hA : A ∈ Icc 6 8) (hB : B ∈ Icc 3 8) (hr : r ∈ Icc 1 2)
    (hu : u ∈ Icc (1 / 4) 8) (hη : 0 < η) (hh : η ≤ 1 / 32)
    (hd : d ∈ Icc (-(1 / 2)) 0) (hE : |E| ≤ 10) (hr3 : B * r ^ 3 = 2 * A)
    (hnear : |u - r| ≤ 5 * η) :
    |(B * u + (A * (1 + d * (η * u)) + (η * u) ^ 2 * E) / u ^ 2) / (1 - η * u) -
      (3 / 2 * B * r + η * (B * r ^ 2 * (1 + (1 + d) / 2)))| ≤ 1546 * η ^ 2 := by
  let x := η * u
  let G (v : ℝ) := A / v ^ 2 + B * v
  let H (v : ℝ) := A * (1 + d) / v + B * v ^ 2
  have u0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have r0 : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hu.2 hη.le).trans (by linarith)
  have hg : 0 < 1 - x := by linarith
  have hu_lower : 3 / 4 ≤ u := by
    linarith [(abs_le.mp hnear).1, hr.1, hh]
  have hu_upper : u ≤ 9 / 4 := by
    linarith [(abs_le.mp hnear).2, hr.2, hh]
  have hu2 : (9 / 16 : ℝ) ≤ u ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hu_lower) (show 0 ≤ u + 3 / 4 by linarith)
    nlinarith only [h]
  have hBr : 3 / 2 * B * r = G r := by
    unfold G
    field_simp [r0.ne']
    linear_combination hr3
  have hH : B * r ^ 2 * (1 + (1 + d) / 2) = H r := by
    unfold H
    field_simp [r0.ne']
    linear_combination (1 + d) * hr3
  have hsplit :
      (B * u + (A * (1 + d * x) + x ^ 2 * E) / u ^ 2) / (1 - x) =
      G u + η * H u + η ^ 2 * ((E + A * (1 + d) + B * u ^ 3) / (1 - x)) := by
    have hηu : 0 < 1 - η * u := hg
    have hηu' : 1 - u * η ≠ 0 := by rw [mul_comm u η]; exact hηu.ne'
    change (B * u + (A * (1 + d * (η * u)) + (η * u)^2 * E) / u^2) / (1 - η * u) = _
    apply (div_eq_iff hηu.ne').mpr
    dsimp only [G,H,x]
    rw [add_mul, mul_assoc (η ^ 2), div_mul_cancel₀ _ hηu.ne']
    field_simp [u0.ne', hηu.ne', hηu']
    ring
  have hfactor : G u - G r = B * (2 * u + r) / (2 * u ^ 2) * (u - r) ^ 2 := by
    unfold G
    field_simp [r0.ne', u0.ne']
    linear_combination (u ^ 2 - r ^ 2) * hr3
  have hdiff : H u - H r = (B * (u + r) - A * (1 + d) / (u * r)) * (u - r) := by
    unfold H
    field_simp [r0.ne', u0.ne']
    ring
  have hA0 : 0 ≤ A := by linarith [hA.1]
  have hB0 : 0 ≤ B := by linarith [hB.1]
  have hd₁ : 1 + d ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hGcoef : |B * (2 * u + r) / (2 * u ^ 2)| ≤ 47 := by
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity)).mpr
    have htop := mul_le_mul hB.2 (show 2 * u + r ≤ 13 / 2 by linarith [hu_upper, hr.2])
      (by positivity) (by norm_num)
    linarith
  have hHcoef : |B * (u + r) - A * (1 + d) / (u * r)| ≤ 45 := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ B * (u + r)),
      abs_of_nonneg (by have := hd₁.1; positivity : 0 ≤ A * (1 + d) / (u * r))]
    have hfirst := mul_le_mul hB.2 (show u + r ≤ 17 / 4 by linarith [hu_upper, hr.2])
      (by positivity) (by norm_num)
    have hsecond : A * (1 + d) / (u * r) ≤ 32 / 3 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have htop := mul_le_mul hA.2 hd₁.2 hd₁.1 (by norm_num)
      have hbot := mul_le_mul hu_lower hr.1 (by norm_num : 0 ≤ (1 : ℝ)) u0.le
      linarith
    linarith
  have htail : |(E + A * (1 + d) + B * u ^ 3) / (1 - x)| ≤ 146 := by
    rw [abs_div, abs_of_nonneg hg.le]
    apply (div_le_iff₀ hg).mpr
    have hsum : |E + A * (1 + d) + B * u ^ 3| ≤ 873 / 8 := by
      have h₁ : |A * (1 + d)| ≤ 8 := by
        rw [abs_of_nonneg (mul_nonneg hA0 hd₁.1)]
        exact (mul_le_mul hA.2 hd₁.2 hd₁.1 (by norm_num)).trans_eq (by norm_num)
      have h₂ : |B * u ^ 3| ≤ 729 / 8 := by
        rw [abs_of_nonneg (by positivity)]
        exact (mul_le_mul hB.2 (pow_le_pow_left₀ u0.le hu_upper _) (by positivity) (by norm_num)).trans (by norm_num)
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    linarith
  have hGerr : |G u - G r| ≤ 1175 * η ^ 2 := by
    rw [hfactor, abs_mul, abs_pow]
    exact (mul_le_mul hGcoef (pow_le_pow_left₀ (abs_nonneg _) hnear _) (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  have hHerr : |η * (H u - H r)| ≤ 225 * η ^ 2 := by
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg hη.le]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hHcoef hnear (abs_nonneg _) (by norm_num)) hη.le).trans_eq (by ring)
  have hterr : |η ^ 2 * ((E + A * (1 + d) + B * u ^ 3) / (1 - x))| ≤ 146 * η ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg η)]
    exact (mul_le_mul_of_nonneg_left htail (sq_nonneg η)).trans_eq (by ring)
  change |(B * u + (A * (1 + d * x) + x ^ 2 * E) / u ^ 2) / (1 - x) -
      (3 / 2 * B * r + η * (B * r ^ 2 * (1 + (1 + d) / 2)))| ≤ _
  rw [hBr, hH, hsplit]
  have heq : G u + η * H u + η ^ 2 * ((E + A * (1 + d) + B * u ^ 3) / (1 - x)) -
      (G r + η * H r) =
        (G u - G r) + η * (H u - H r) + η ^ 2 * ((E + A * (1 + d) + B * u ^ 3) / (1 - x)) := by ring
  rw [heq]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by
    nlinarith only [hGerr, hHerr, hterr, sq_nonneg η])

private theorem remainder_bounds {t p x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    |valueRemainder t p x| ≤ 10 ∧ |derivRemainder t p x| ≤ 20 := by
  let v := Real.sqrt (1 - t * x)
  have ht0 := ht.1
  have ht1 := ht.2
  have hp0 := hp.1
  have hp1 := hp.2
  have htx0 := mul_nonneg ht0 hx.1
  have htx1 : t * x ≤ 1 / 4 := (mul_le_of_le_one_left hx.1 ht1).trans hx.2
  have hv : 1 / 2 ≤ v := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hv0 : 0 < v := by linarith
  have hh0 := Real.sqrt_nonneg (1 - t)
  have hh1 : Real.sqrt (1 - t) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hJ : capFactor t ∈ Icc (0 : ℝ) 1 := by unfold capFactor; exact ⟨by linarith, by linarith⟩
  have hA0 : 0 ≤ pole t := by unfold pole; linarith
  have hA8 : pole t ≤ 8 := by unfold pole; linarith
  have hAt : pole t * t ^ 2 ≤ 8 :=
    (mul_le_of_le_one_right hA0 (pow_le_one₀ ht0 ht1)).trans hA8
  have hD0 : 4 ≤ 4 * (1 + v) ^ 2 := by
    nlinarith [sq_nonneg v]
  have hD1 : 2 ≤ 4 * v * (1 + v) := by
    nlinarith [sq_nonneg v]
  have hsq : pole t * t ^ 2 / (4 * (1 + v) ^ 2) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hdsq : pole t * t ^ 2 / (4 * v * (1 + v)) ≤ 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h8 : 0 ≤ 8 - 2 * t * x := by rw [mul_assoc]; linarith
  have h16 : 0 ≤ 16 - 6 * t * x := by rw [mul_assoc]; linarith
  have hTail {b M : ℝ} (hb : 0 ≤ b) (hM : b ≤ M) : p * b * capFactor t ≤ M :=
    (mul_le_of_le_one_right (mul_nonneg hp0 hb) hJ.2).trans ((mul_le_of_le_one_left hb hp1).trans hM)
  have htail₀ := hTail h8 (show 8 - 2 * t * x ≤ 8 by rw [mul_assoc]; linarith)
  have htail₁ := hTail h16 (show 16 - 6 * t * x ≤ 16 by rw [mul_assoc]; linarith)
  have hJ0 := hJ.1
  constructor
  · change |(-pole t) * t ^ 2 / (4 * (1 + v) ^ 2) - p * (8 - 2 * t * x) * capFactor t| ≤ 10
    rw [neg_mul, neg_div]
    have ha : 0 ≤ pole t * t ^ 2 / (4 * (1 + v) ^ 2) := by positivity
    have hb := mul_nonneg (mul_nonneg hp0 h8) hJ0
    rw [abs_of_nonpos (by linarith)]
    linarith
  · change |(-pole t) * t ^ 2 / (4 * v * (1 + v)) - p * (16 - 6 * t * x) * capFactor t| ≤ 20
    rw [neg_mul, neg_div]
    have ha : 0 ≤ pole t * t ^ 2 / (4 * v * (1 + v)) := by positivity
    have hb := mul_nonneg (mul_nonneg hp0 h16) hJ0
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Uniform second-order terms for the optimal inner ratio and cost at fixed total tolerance. -/
theorem weighted_tolerance_expansion {γ η t p : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hη' : η ≤ 1 / 32)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    let r := (4 / (1 + Real.sqrt (1 - t))) ^ ((1 : ℝ) / 3)
    let L := 4 * (1 + Real.sqrt (1 - t))
    let B := L * (1 - t / 4)
    let a := 1 - (1 + p) * t / 4
    let k := r ^ 2 * (a - 4) / 6
    let w := B * r ^ 2 * (1 + a / 2)
    let cost := fun z : ℝ × ℝ => weightedCost (γ * η ^ 3 * p) (γ * η ^ 3 * (1 - p)) γ t z.1 z.2
    ∀ z ∈ legalRatios, IsMinOn cost legalRatios z →
      z.2 = 1 ∧ |z.1 - r * η - k * η ^ 2| ≤ 182 * η ^ 3 ∧
      |cost z / γ - L - (3 / 2 : ℝ) * B * r * η - w * η ^ 2| ≤ 1546 * η ^ 3 := by
  dsimp only
  intro z hz hm
  let q := γ * η ^ 3
  have hq : 0 < q := mul_pos hγ (pow_pos hη 3)
  have hpα : 0 ≤ q * p := mul_nonneg hq.le hp.1
  have hpβ : 0 ≤ q * (1 - p) := mul_nonneg hq.le (sub_nonneg.mpr hp.2)
  have hqγ : q ≤ γ :=
    mul_le_of_le_one_right hγ.le (pow_le_one₀ hη.le (by linarith))
  have hαγ : q * p ≤ γ := (mul_le_of_le_one_right hq.le hp.2).trans hqγ
  have hy : z.2 = 1 := by
    rcases lt_or_eq_of_le hp.2 with hlt | heq
    · exact (weighted_outer_endpoint_criterion hpα
        (mul_pos hq (sub_pos.mpr hlt)) hγ.le).2.1.mpr hαγ t ht z ⟨hz, hm⟩
    · subst p
      have hm' : IsMinOn (fun z => weightedCost q 0 γ t z.1 z.2) legalRatios z := by
        simpa only [mul_one, sub_self, mul_zero] using hm
      obtain ⟨z₁, _, h₁, _, _, hcap⟩ := weighted_zero_inner_transition hq hγ
      have h := hcap t ht z ⟨hz, hm'⟩
      rw [h₁.mpr hqγ, min_eq_left ht.2] at h
      exact mul_left_cancel₀ ht.1.ne' (h.trans (mul_one _).symm)
  let x := z.1
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.1.trans_le hz.2.2⟩
  let A := pole t
  let B := outerSlope t
  let d := linear t p
  let u := x / η
  let r := (4 / (1 + Real.sqrt (1 - t))) ^ ((1 : ℝ) / 3)
  have hxu : η * u = x := mul_div_cancel₀ _ hη.ne'
  have hscale {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
      weightedCost (q * p) (q * (1 - p)) γ t s 1 / γ - base t =
        B * s / (1 - s) + η ^ 3 * numerator t p s / (s ^ 2 * (1 - s)) := by
    rw [slice_eq ht hp hq.le hγ.le hs]
    dsimp [q, B]
    field_simp [hγ.ne', hs.1.ne', (sub_pos.mpr hs.2).ne']
    ring
  have hN : 0 ≤ numerator t p x := by
    have h0 : 0 ≤ weightedCost p (1 - p) 0 t x 1 := by
      unfold weightedCost
      have ht0 := ht.1
      positivity
    have he := slice_eq ht hp (show 0 ≤ (1 : ℝ) by norm_num) (show 0 ≤ (0 : ℝ) by norm_num) hx
    norm_num at he
    rw [he] at h0
    have hden : 0 < x ^ 2 * (1 - x) := mul_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)
    simpa only [zero_mul] using (le_div_iff₀ hden).mp h0
  let f (s : ℝ) := B * s / (1 - s) + η ^ 3 * numerator t p s / (s ^ 2 * (1 - s))
  have hmin {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : f x ≤ f s := by
    have h := hm (show (s, (1 : ℝ)) ∈ legalRatios from ⟨hs.1, hs.2, le_rfl⟩)
    change weightedCost (q * p) (q * (1 - p)) γ t x z.2 ≤
      weightedCost (q * p) (q * (1 - p)) γ t s 1 at h
    rw [hy] at h
    have h' := sub_le_sub_right (div_le_div_of_nonneg_right h hγ.le) (base t)
    rwa [hscale hx, hscale hs] at h'
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hu : u ∈ Icc (1 / 4 : ℝ) 8 :=
    localization ht' hp hη hη' hx hN (hmin ⟨hη, by linarith⟩)
  have hx' : x ∈ Icc (0 : ℝ) (1 / 4) := ⟨hx.1.le, by
    rw [← hxu]
    exact (mul_le_mul_of_nonneg_left hu.2 hη.le).trans (by linarith)⟩
  have htx : 0 < 1 - t * x := by
    have h := (mul_le_of_le_one_left hx'.1 ht'.2).trans hx'.2
    linarith
  have hloc : IsLocalMin f x := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
    exact hmin hs
  let E := valueRemainder t p x
  let F := derivRemainder t p x
  have hEF : |E| ≤ 10 ∧ |F| ≤ 20 := remainder_bounds ht' hp hx'
  have hNe : numerator t p x = A * (1 + d * x) + x ^ 2 * E := numerator_expand htx
  have hNd : HasDerivAt (numerator t p) (A * d + x * F) x := numerator_derivative htx
  have hst := stationary_eq hx hNd hloc
  rw [hNe] at hst
  have hu3 : B * u ^ 3 = 2 * A + A * (d - 3) * (η * u) +
      (η * u) ^ 2 * ((2 - 3 * (η * u)) * E - (1 - η * u) * F - 2 * A * d) := by
    rw [hxu]
    apply mul_left_cancel₀ (pow_ne_zero 3 hη.ne')
    rw [← mul_assoc, mul_comm (η ^ 3) B, mul_assoc, ← mul_pow, hxu]
    linear_combination hst
  have hA : A ∈ Icc 6 8 := by
    dsimp [A,pole]
    exact ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
  let s := Real.sqrt (1 - t)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [ht'.1]⟩
  have hB : B ∈ Icc 3 8 := by
    change 3 ≤ 4 * (1 + s) * (1 - t / 4) ∧ 4 * (1 + s) * (1 - t / 4) ≤ 8
    exact ⟨by nlinarith [ht'.2, mul_nonneg hs0 (show 0 ≤ 1 - t / 4 by linarith [ht'.2])],
      by nlinarith [mul_nonneg ht'.1 (show 0 ≤ 1 + s by linarith)]⟩
  have hd : d ∈ Icc (-(1 / 2)) 0 := by
    dsimp [d, linear]
    have h : (1 + p) * t ≤ 2 :=
      (mul_le_of_le_one_right (by linarith [hp.1]) ht'.2).trans (by linarith [hp.2])
    exact ⟨by linarith, by nlinarith [mul_nonneg (show 0 ≤ 1 + p by linarith [hp.1]) ht'.1]⟩
  let v := 4 / (1 + s)
  have hv0 : 0 < v := by dsimp [v]; positivity
  have hr0 : 0 < r := Real.rpow_pos_of_pos hv0 _
  have hrv : r ^ 3 = v := by
    change (v ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = v
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
    norm_num
  have hv1 : 1 ≤ v := (le_div_iff₀ (by positivity : 0 < 1 + s)).2 (by linarith)
  have hv8 : v ≤ 8 := (div_le_iff₀ (by positivity : 0 < 1 + s)).2 (by linarith)
  have hr : r ∈ Icc 1 2 := by
    constructor
    · by_contra! h
      have hc := pow_lt_pow_left₀ h hr0.le (show 3 ≠ 0 by decide)
      rw [hrv] at hc
      norm_num at hc
      linarith
    · by_contra! h
      have hc := pow_lt_pow_left₀ h (show (0 : ℝ) ≤ 2 by norm_num) (show 3 ≠ 0 by decide)
      rw [hrv] at hc
      norm_num at hc
      linarith
  have hBr : B * r ^ 3 = 2 * A := by
    rw [hrv]
    change 4 * (1 + s) * (1 - t / 4) * (4 / (1 + s)) = 2 * (8 - 2 * t)
    have hden : 1 + s ≠ 0 := by positivity
    field_simp [hden]
    ring
  obtain ⟨hnear, hratio⟩ := ratio_estimates hA hB hr hu hη hη' hd hEF.1 hEF.2 hBr hu3
  have hvalue := value_estimate hA hB hr hu hη hη' hd hEF.1 hBr hnear
  have hratio' := mul_le_mul_of_nonneg_left hratio hη.le
  have hvalue' := mul_le_mul_of_nonneg_left hvalue hη.le
  let k := r ^ 2 * (1 + d - 4) / 6
  let w := B * r ^ 2 * (1 + (1 + d) / 2)
  have ha : 1 - (1 + p) * t / 4 = 1 + d := by dsimp [d, linear]; ring
  rw [ha]
  change z.2 = 1 ∧ |x - r * η - k * η ^ 2| ≤ _ ∧
    |weightedCost (q * p) (q * (1 - p)) γ t x z.2 / γ - base t - (3 / 2 : ℝ) * B * r * η - w * η ^ 2| ≤ _
  refine ⟨hy, ?_, ?_⟩
  · have hk : k = r ^ 2 * (d - 3) / 6 := by dsimp [k]; ring
    have hid : x - r * η - k * η ^ 2 = η * (u - r - k * η) := by
      rw [← hxu]
      ring
    rw [hid, abs_mul, abs_of_nonneg hη.le, hk]
    convert hratio' using 1
    ring
  · rw [hy]
    have hsc := hscale hx
    change weightedCost (q * p) (q * (1 - p)) γ t x 1 / γ - base t = f x at hsc
    rw [hsc]
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    have hgap : 0 < 1 - η * u := by rw [hxu]; exact sub_pos.mpr hx.2
    let J := (B * u + (A * (1 + d * (η * u)) + (η * u) ^ 2 * E) / u ^ 2) / (1 - η * u)
    have hf : f x = η * J := by
      dsimp only [f]
      rw [hNe, ← hxu]
      dsimp only [J]
      field_simp [hu0.ne', hη.ne', hgap.ne']
    rw [hf]
    have hid : η * J - (3 / 2 : ℝ) * B * r * η - w * η ^ 2 =
        η * (J - ((3 / 2 : ℝ) * B * r + η * w)) := by ring
    rw [hid, abs_mul, abs_of_nonneg hη.le]
    convert hvalue' using 1
    ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExpansion
