/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceWidth
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceWidth
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Continuity]
   utility: none
   digest: The first share-width correction to the attained weighted anchor-share gain. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The quadratic share dependence of the attained discount at small tolerance. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceWidth

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (allocationCost anchor discount endpoint_sub endpointDeriv minimizing_derivative_zero outer profile
    profileDeriv reciprocal reciprocalDeriv)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExpansion
  (weighted_tolerance_expansion)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint
  (abs_sub_le_of_quadratic_error)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain
  (weighted_anchor_share_gain_sharp)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)

attribute [local irreducible] weightedCost

private noncomputable def singularWeight (t : ℝ) : ℝ := (8 - 2 * t) * t / 4

private noncomputable def regularWeight (t : ℝ) : ℝ := (8 - 2 * t) * outer t

private noncomputable def discountCenter (s t p : ℝ) : ℝ :=
  let a := (1 + p) * t / 4
  let J := singularWeight t
  let K := regularWeight t
  J / s + K + 2 * t * anchor t + J * ((3 + a) / 6) + s * (K + J * ((3 - a) / 6) ^ 2)

private theorem normalized_stationarity {γ η t p x : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Ioc (0 : ℝ) (1 / 8))
    (hstat : endpointDeriv γ (γ * η ^ 3) t p x = 0) :
    let s := (2 / outer t) ^ ((1 : ℝ) / 3) * η
    let a := (1 + p) * t / 4
    |(x / s) ^ 3 + ((3 + a) / 2) * x - a * x ^ 2 - 1| ≤ 5 * x ^ 3 := by
  intro s a
  let w := Real.sqrt (1 - t * x)
  let E := -(t ^ 2 / (4 * (1 + w) ^ 2))
  let F := -(t ^ 2 / (4 * w * (1 + w)))
  let T := t ^ 3 / (4 * w * (1 + w) ^ 3)
  have ht0 := ht.1
  have ht1 := ht.2
  have hx0 := hx.1
  have hx8 := hx.2
  have hxgap : 0 < 1 - x := by linarith
  have htx : t * x ≤ 1 / 8 := (mul_le_of_le_one_left hx0.le ht1).trans hx8
  have hw : 1 / 2 ≤ w := by
    dsimp [w]
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith only [htx])).2
    linarith only [htx]
  have hw0 : 0 < w := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hw
  have hw1 : 0 < 1 + w := by positivity
  have hw2 : w ^ 2 = 1 - t * x := Real.sq_sqrt (by linarith only [htx])
  have htx' : t * x = 1 - w ^ 2 := by linarith only [hw2]
  have halfAnchor : 0 ≤ anchor t ∧ anchor t ≤ 1 := by
    have hsqrt : Real.sqrt (1 - t) ≤ 1 :=
      (Real.sqrt_le_left zero_le_one).2 (by linarith only [ht0])
    unfold anchor outer
    exact ⟨by linarith [Real.sqrt_nonneg (1 - t)], by linarith⟩
  have hprofile : profile t p x = 1 - a * x + E * x ^ 2 := by
    have hid : (1 + w) / 2 = 1 - (t * x) / 4 - (t * x) ^ 2 / (4 * (1 + w) ^ 2) := by
      rw [htx']
      field_simp [hw1.ne']
      ring
    change (1 + w) / 2 - p * t * x / 4 = _
    rw [hid]
    dsimp [a, E]
    ring
  have hderiv : profileDeriv t p x = -a + F * x := by
    change -t / (4 * w) - p * t / 4 = _
    dsimp [a, F]
    field_simp [hw0.ne', hw1.ne']
    linear_combination hw2
  have hcancel : 2 * E - F = x * T := by
    dsimp [E, F, T]
    field_simp [hw0.ne', hw1.ne']
    linear_combination -hw2
  have habsE : |E| ≤ 1 := by
    have hden : (1 : ℝ) ≤ 4 * (1 + w) ^ 2 := by nlinarith only [hw, sq_nonneg w]
    dsimp [E]
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by positivity)).2 ((pow_le_one₀ ht0.le ht1).trans (by simpa using hden))
  have habsF : |F| ≤ 1 := by
    have hden : (1 : ℝ) ≤ 4 * w * (1 + w) := by nlinarith only [hw, sq_nonneg w]
    dsimp [F]
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by positivity)).2 ((pow_le_one₀ ht0.le ht1).trans (by simpa using hden))
  have habsT : |T| ≤ 1 := by
    have hden : (1 : ℝ) ≤ 4 * w * (1 + w) ^ 3 := by
      calc
        1 ≤ 4 * w := by linarith only [hw]
        _ ≤ _ := le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ (show 1 ≤ 1 + w by linarith only [hw]))
    dsimp [T]
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by positivity)).2 ((pow_le_one₀ ht0.le ht1).trans (by simpa using hden))
  have hpA : p * anchor t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hp.1 halfAnchor.1,
      (mul_le_of_le_one_left halfAnchor.1 hp.2).trans halfAnchor.2⟩
  have herror : |(T - 3 * E + F + p * anchor t) / 2| ≤ 5 := by
    obtain ⟨hE₁, hE₂⟩ := abs_le.mp habsE
    obtain ⟨hF₁, hF₂⟩ := abs_le.mp habsF
    obtain ⟨hT₁, hT₂⟩ := abs_le.mp habsT
    exact abs_le.mpr ⟨by linarith only [hE₂, hF₁, hT₁, hpA.1],
      by linarith only [hE₁, hF₂, hT₂, hpA.2]⟩
  let B := (2 - 3 * x) * profile t p x - x * (1 - x) * profileDeriv t p x +
    p * anchor t * x ^ 3
  have hB : B = 2 - (3 + a) * x + 2 * a * x ^ 2 + (T - 3 * E + F + p * anchor t) * x ^ 3 := by
    dsimp only [B]
    rw [hprofile, hderiv]
    linear_combination x ^ 2 * hcancel
  have hid : (8 - 2 * t) * γ * (outer t * x ^ 3 - η ^ 3 * B) =
      x ^ 3 * (1 - x) ^ 2 * endpointDeriv γ (γ * η ^ 3) t p x := by
    unfold endpointDeriv reciprocal reciprocalDeriv
    dsimp only [B]
    field_simp [hx0.ne', hxgap.ne']
    ring
  have hstat' : outer t * x ^ 3 = η ^ 3 * B := by
    rw [hstat, mul_zero] at hid
    exact sub_eq_zero.mp (mul_eq_zero.mp hid |>.resolve_left
      (mul_ne_zero (by linarith only [ht1]) hγ.ne'))
  have hO : 0 < outer t := by unfold outer; positivity
  have hs : s ^ 3 = (2 / outer t) * η ^ 3 := by
    dsimp [s]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 / outer t)]
    norm_num
  have hfrac : (x / s) ^ 3 = B / 2 := by
    rw [div_pow, hs]
    apply (div_eq_iff (by positivity : (2 / outer t) * η ^ 3 ≠ 0)).2
    field_simp [hO.ne']
    nlinarith only [hstat']
  have hdecomp : (x / s) ^ 3 + ((3 + a) / 2) * x - a * x ^ 2 - 1 =
      ((T - 3 * E + F + p * anchor t) / 2) * x ^ 3 := by
    rw [hfrac, hB]
    ring
  rw [hdecomp, abs_mul, abs_of_nonneg (pow_pos hx0 3).le]
  exact mul_le_mul_of_nonneg_right herror (pow_pos hx0 3).le

private theorem cubic_depth_error {s a x : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) (1 / 16)) (ha : a ∈ Icc (0 : ℝ) (1 / 2))
    (hxl : (3 / 4) * s ≤ x) (hxu : x ≤ (5 / 4) * s)
    (hstat : |(x / s) ^ 3 + ((3 + a) / 2) * x - a * x ^ 2 - 1| ≤ 5 * x ^ 3) :
    let b := (3 + a) / 6
    let z := s - b * s ^ 2 + (a / 3) * s ^ 3
    (3 / 4) * s ≤ z ∧ z ≤ s ∧ |x - z| ≤ 24 * s ^ 4 := by
  intro b z
  let r := -b + a / 3 * s
  let H (v : ℝ) := (v / s) ^ 3 + 3 * b * v - a * v ^ 2 - 1
  have hs0 := hs.1
  have hs16 := hs.2
  have ha0 := ha.1
  have ha1 := ha.2
  have hb₁ : 1 / 2 ≤ b := by dsimp [b]; linarith only [ha0]
  have hb₂ : b ≤ 7 / 12 := by dsimp [b]; linarith only [ha1]
  have hrs₀ : 0 ≤ a / 3 * s := by positivity
  have hrs₁ : a / 3 * s ≤ 1 / 96 := by
    nlinarith only [mul_le_mul ha1 hs16 hs0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hr₀ : -(7 / 12) ≤ r := by dsimp [r]; linarith only [hb₂, hrs₀]
  have hr₁ : r ≤ 0 := by dsimp [r]; linarith only [hb₁, hrs₁]
  have hz' : z = s * (1 + r * s) := by dsimp [z, r]; ring
  have hrs : -(1 / 4) ≤ r * s := by
    have h := mul_le_mul_of_nonneg_right hr₀ hs0.le
    linarith only [h, hs16]
  have hzl : (3 / 4) * s ≤ z := by
    rw [hz', mul_comm (3 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hrs]) hs0.le
  have hzu : z ≤ s := by
    rw [hz']
    have hr' := mul_nonpos_of_nonpos_of_nonneg hr₁ hs0.le
    exact mul_le_of_le_one_right hs0.le (by linarith only [hr'])
  have hx0 : 0 < x := (mul_pos (by norm_num) hs0).trans_le hxl
  have hz0 : 0 < z := (mul_pos (by norm_num) hs0).trans_le hzl
  have hHx : |H x| ≤ 10 * s ^ 3 := by
    have h := pow_le_pow_left₀ hx0.le hxu 3
    calc
      _ ≤ 5 * x ^ 3 := by
        unfold H b
        convert hstat using 2
        ring
      _ ≤ _ := by nlinarith only [h, pow_pos hs0 3]
  have hpoly : H z = s ^ 3 * (r ^ 3 - a * r - a * r ^ 2 * s) := by
    have htrial : z / s = 1 + r * s := by
      rw [hz', mul_comm s, mul_div_cancel_right₀ _ hs0.ne']
    unfold H
    rw [htrial, hz']
    dsimp only [r, b]
    ring
  have habsr : |r| ≤ 1 := abs_le.mpr ⟨by linarith only [hr₀], hr₁.trans zero_le_one⟩
  have hr₂ : r ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_one₀ (abs_nonneg r) habsr)
  have hr₃ : |r ^ 3| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg r) habsr
  have har : |a * r| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact (mul_le_of_le_one_right ha0 habsr).trans ha1
  have hars : |a * r ^ 2 * s| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by positivity)]
    have h := mul_le_of_le_one_right ha0 hr₂
    exact (mul_le_of_le_one_right (by positivity) (hs16.trans (by norm_num))).trans (h.trans ha1)
  have hHz : |H z| ≤ 2 * s ^ 3 := by
    rw [hpoly, abs_mul, abs_of_nonneg (pow_pos hs0 3).le, mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (pow_pos hs0 3).le
    have h := abs_add_le (r ^ 3 + -(a * r)) (-(a * r ^ 2 * s))
    rw [abs_neg] at h
    have h' := abs_add_le (r ^ 3) (-(a * r))
    rw [abs_neg] at h'
    have hsum : |r ^ 3| + |a * r| + |a * r ^ 2 * s| ≤ 2 := by
      linarith only [hr₃, har, hars]
    have hpair := add_le_add h' (le_refl |a * r ^ 2 * s|)
    simpa only [sub_eq_add_neg] using h.trans (hpair.trans hsum)
  let Q := (x ^ 2 + x * z + z ^ 2) / s ^ 3 + 3 * b - a * (x + z)
  have hfactor : H x - H z = (x - z) * Q := by
    dsimp only [H, Q]
    field_simp [hs0.ne']
    ring
  have hQlower : 1 / (2 * s) ≤ Q := by
    have hnum : s ^ 2 / 2 ≤ x ^ 2 + x * z + z ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ (3 / 4) * s) hzl 2
      nlinarith only [h, sq_nonneg x, sq_nonneg s, mul_nonneg hx0.le hz0.le]
    have hfirst : 1 / (2 * s) ≤ (x ^ 2 + x * z + z ^ 2) / s ^ 3 := by
      convert div_le_div_of_nonneg_right hnum (pow_pos hs0 3).le using 1
      field_simp [hs0.ne']
    have hxz : x + z ≤ 1 := by linarith only [hxu, hzu, hs16]
    have hsecond : 0 ≤ 3 * b - a * (x + z) := by
      have h := (mul_le_of_le_one_right ha0 hxz).trans ha1
      linarith only [h, hb₁]
    unfold Q
    linarith only [hfirst, hsecond]
  have hQpos : 0 ≤ Q := (by positivity : 0 ≤ 1 / (2 * s)).trans hQlower
  have hdiff : |H x - H z| ≤ 12 * s ^ 3 := by
    have h := abs_add_le (H x) (-H z)
    rw [← sub_eq_add_neg, abs_neg] at h
    exact h.trans (by linarith only [hHx, hHz])
  rw [hfactor, abs_mul, abs_of_nonneg hQpos] at hdiff
  refine ⟨hzl, hzu, ?_⟩
  have h := (mul_le_mul_of_nonneg_left hQlower (abs_nonneg (x - z))).trans hdiff
  rw [mul_one_div] at h
  exact ((div_le_iff₀ (by positivity : 0 < 2 * s)).1 h).trans_eq (by ring)

private theorem cubic_reciprocal_error {s a x : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) (1 / 16)) (ha : a ∈ Icc (0 : ℝ) (1 / 2))
    (hxl : (3 / 4) * s ≤ x) (hxu : x ≤ (5 / 4) * s)
    (hstat : |(x / s) ^ 3 + ((3 + a) / 2) * x - a * x ^ 2 - 1| ≤ 5 * x ^ 3) :
    |1 / x - (1 / s + (3 + a) / 6 + ((3 - a) / 6) ^ 2 * s)| ≤ 44 * s ^ 2 := by
  let b := (3 + a) / 6
  let h := (3 - a) / 6
  let z := s - b * s ^ 2 + (a / 3) * s ^ 3
  let U := 1 / s + b + h ^ 2 * s
  obtain ⟨hzl, _, hz⟩ := cubic_depth_error hs ha hxl hxu hstat
  change (3 / 4) * s ≤ z at hzl
  change |x - z| ≤ 24 * s ^ 4 at hz
  have hs0 := hs.1
  have hs16 := hs.2
  have ha0 := ha.1
  have ha1 := ha.2
  have hslo : 0 < (3 / 4) * s := by positivity
  have hx0 := hslo.trans_le hxl
  have hz0 := hslo.trans_le hzl
  have hb : b ∈ Icc (0 : ℝ) 1 := by
    dsimp [b]
    exact ⟨by linarith only [ha0], by linarith only [ha1]⟩
  have hh : h ∈ Icc (0 : ℝ) (1 / 2) := by
    dsimp [h]
    exact ⟨by linarith only [ha1], by linarith only [ha0]⟩
  have hh₂ : h ^ 2 ≤ 1 / 4 := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hh.1 hh.2 2
      _ = _ := by norm_num
  have hcoeff₃ : |b * (a / 3 - h ^ 2)| ≤ 1 / 2 := by
    have hm : |a / 3 - h ^ 2| ≤ 1 / 2 := abs_le.mpr
      ⟨by linarith only [ha0, hh₂], by linarith only [ha1, sq_nonneg h]⟩
    rw [abs_mul, abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans hm
  have hcoeff₄ : |(a / 3) * h ^ 2| ≤ 1 / 4 := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (sq_nonneg h) (by linarith only [ha1])).trans hh₂
  have hid : z * U - 1 = b * (a / 3 - h ^ 2) * s ^ 3 + (a / 3) * h ^ 2 * s ^ 4 := by
    dsimp [z, U, h, b]
    field_simp [hs0.ne']
    ring
  have htrial : |z * U - 1| ≤ (3 / 4) * s ^ 3 := by
    rw [hid]
    calc
      _ ≤ |b * (a / 3 - h ^ 2) * s ^ 3| + |(a / 3) * h ^ 2 * s ^ 4| := abs_add_le _ _
      _ ≤ (1 / 2) * s ^ 3 + (1 / 4) * s ^ 4 := by
        rw [abs_mul _ (s ^ 3), abs_mul _ (s ^ 4), abs_of_nonneg (pow_pos hs0 3).le,
          abs_of_nonneg (pow_pos hs0 4).le]
        exact add_le_add (mul_le_mul_of_nonneg_right hcoeff₃ (pow_pos hs0 3).le)
          (mul_le_mul_of_nonneg_right hcoeff₄ (pow_pos hs0 4).le)
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left (hs16.trans (by norm_num : (1 : ℝ) / 16 ≤ 1))
          (pow_pos hs0 3).le]
  have hzinv : |1 / z - U| ≤ s ^ 2 := by
    rw [show 1 / z - U = (1 - z * U) / z by field_simp [hz0.ne']]
    rw [abs_div, abs_of_pos hz0, abs_sub_comm]
    apply (div_le_iff₀ hz0).2
    exact htrial.trans (by nlinarith only [mul_le_mul_of_nonneg_left hzl (sq_nonneg s)])
  have hxzinv : |1 / x - 1 / z| ≤ 43 * s ^ 2 := by
    rw [show 1 / x - 1 / z = (z - x) / (x * z) by field_simp [hx0.ne', hz0.ne']]
    rw [abs_div, abs_of_pos (mul_pos hx0 hz0), abs_sub_comm]
    apply (div_le_iff₀ (mul_pos hx0 hz0)).2
    have hxz := mul_le_mul hxl hzl hslo.le hx0.le
    have hbound := mul_le_mul_of_nonneg_left hxz (show 0 ≤ 43 * s ^ 2 by positivity)
    exact hz.trans (by nlinarith only [hbound, pow_pos hs0 4])
  change |1 / x - U| ≤ _
  exact (abs_sub_le _ (1 / z) _).trans (by linarith only [hzinv, hxzinv])

private theorem optimizer_discount_error {γ η t p : ℝ}
    (hγ : 0 < γ) (hη : η ∈ Ioc (0 : ℝ) (1 / 32))
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    {z : ℝ × ℝ} (hz : z ∈ legalRatios)
    (hm : IsMinOn (allocationCost γ η t p) legalRatios z) :
    let s := (2 / outer t) ^ ((1 : ℝ) / 3) * η
    z.2 = 1 ∧ |discount t z.1 - discountCenter s t p| ≤ 552 * η ^ 2 := by
  intro s
  let u := (2 / outer t) ^ ((1 : ℝ) / 3)
  let a := (1 + p) * t / 4
  let x := z.1
  have ht0 := ht.1
  have ht1 := ht.2
  have hη0 := hη.1
  have hη32 := hη.2
  have hsqrt : Real.sqrt (1 - t) ≤ 1 :=
    (Real.sqrt_le_left zero_le_one).2 (by linarith only [ht0])
  have hO : outer t ∈ Icc (1 / 2 : ℝ) 1 := by
    unfold outer
    exact ⟨by linarith only [Real.sqrt_nonneg (1 - t)], by linarith only [hsqrt]⟩
  have hO0 : 0 < outer t := (by norm_num : 0 < (1 : ℝ) / 2).trans_le hO.1
  have hu₁ : 1 ≤ u := Real.one_le_rpow ((le_div_iff₀ hO0).2 (by linarith only [hO.2]))
    (by norm_num)
  have hu₂ : u ≤ 2 := by
    have hbase : 2 / outer t ≤ (2 : ℝ) ^ (3 : ℝ) := by
      rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
      exact (div_le_iff₀ hO0).2 (by linarith only [hO.1])
    have h := Real.rpow_le_rpow (by positivity) hbase (by norm_num : 0 ≤ (1 : ℝ) / 3)
    rwa [← Real.rpow_mul (by norm_num), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at h
  have hsη : η ≤ s := le_mul_of_one_le_left hη0.le hu₁
  have hs' : s ≤ 2 * η := mul_le_mul_of_nonneg_right hu₂ hη0.le
  have hs0 : 0 < s := hη0.trans_le hsη
  have hs16 : s ≤ 1 / 16 := by linarith only [hs', hη32]
  have ha : a ∈ Icc (0 : ℝ) (1 / 2) := by
    have hp0 : 0 ≤ 1 + p := by linarith only [hp.1]
    have hp1 : 1 + p ≤ 2 := by linarith only [hp.2]
    have ha' := mul_le_mul hp1 ht1 ht0.le (by norm_num : (0 : ℝ) ≤ 2)
    dsimp [a]
    exact ⟨by positivity, by linarith only [ha']⟩
  have hu_eq : (4 / (1 + Real.sqrt (1 - t))) ^ ((1 : ℝ) / 3) = u := by
    dsimp [u, outer]
    congr 1
    have hden : 1 + Real.sqrt (1 - t) ≠ 0 := by positivity
    field_simp [hden]
    ring
  obtain ⟨hy, he, _⟩ := weighted_tolerance_expansion hγ hη0 hη32 ht hp z hz hm
  rw [hu_eq] at he
  have hres : |x - s + u ^ 2 * ((3 + a) / 6) * η ^ 2| ≤ 182 * η ^ 3 := by
    convert he using 2
    dsimp [a, x, s]
    ring
  have hquad : 0 ≤ u ^ 2 * ((3 + a) / 6) * η ^ 2 := by have := ha.1; positivity
  have hquad' : u ^ 2 * ((3 + a) / 6) * η ^ 2 ≤ (7 / 6) * s * η := by
    have hb : (3 + a) / 6 ≤ 7 / 12 := by linarith only [ha.2]
    have hb0 : 0 ≤ (3 + a) / 6 := by have := ha.1; positivity
    have hub := mul_le_mul hu₂ hb hb0 (by norm_num : (0 : ℝ) ≤ 2)
    change _ ≤ (7 / 6) * (u * η) * η
    nlinarith only [mul_le_mul_of_nonneg_right hub
      (show 0 ≤ u * η ^ 2 from mul_nonneg (zero_le_one.trans hu₁) (sq_nonneg η))]
  have he' : 182 * η ^ 3 ≤ (182 / 32) * s * η := by
    nlinarith only [mul_le_mul_of_nonneg_right hη32 (sq_nonneg η),
      mul_le_mul_of_nonneg_right hsη hη0.le]
  have hδ : |x - s| ≤ 7 * s * η := by
    have heq : x - s = (x - s + u ^ 2 * ((3 + a) / 6) * η ^ 2) +
        -(u ^ 2 * ((3 + a) / 6) * η ^ 2) := by ring
    conv_lhs => rw [heq]
    exact (abs_add_le _ _).trans (by
      rw [abs_neg, abs_of_nonneg hquad]
      nlinarith only [hres, hquad', he', mul_pos hs0 hη0])
  have hgap : 7 * s * η ≤ s / 4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hη32 hs0.le, hs0]
  have hxl : (3 / 4) * s ≤ x := by linarith only [(abs_le.mp hδ).1, hgap]
  have hxu : x ≤ (5 / 4) * s := by linarith only [(abs_le.mp hδ).2, hgap]
  have hx0 : 0 < x := (mul_pos (by norm_num) hs0).trans_le hxl
  have hx8 : x ≤ 1 / 8 := by linarith only [hxu, hs16]
  have hstat := normalized_stationarity hγ hη0 ht hp ⟨hx0, hx8⟩
    (minimizing_derivative_zero hγ hη0 ht hp hz hy hm)
  have hi := cubic_reciprocal_error ⟨hs0, hs16⟩ ha hxl hxu hstat
  have hgap0 : 0 < 1 - x := by linarith only [hx8]
  have hreg : |1 / (1 - x) - 1 - s| ≤ 9 * s ^ 2 := by
    have hform : 1 / (1 - x) - 1 - s = (x - s) + x ^ 2 / (1 - x) := by
      field_simp [hgap0.ne']
      ring
    have hfrac : x ^ 2 / (1 - x) ≤ 2 * s ^ 2 := by
      apply (div_le_iff₀ hgap0).2
      have hxx := pow_le_pow_left₀ hx0.le hxu 2
      have hden := mul_le_mul_of_nonneg_left (show 7 / 8 ≤ 1 - x by linarith only [hx8])
        (show 0 ≤ 2 * s ^ 2 by positivity)
      nlinarith only [hxx, hden, sq_nonneg s]
    have hsη₂ := mul_le_mul_of_nonneg_left hsη (show 0 ≤ 7 * s by positivity)
    rw [hform]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg x) hgap0.le)]
      linarith only [hδ, hfrac, hsη₂])
  have hP : 0 ≤ 8 - 2 * t := by linarith only [ht1]
  have hJ : singularWeight t ∈ Icc (0 : ℝ) (3 / 2) := by
    unfold singularWeight
    refine ⟨by positivity, ?_⟩
    have hj := mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 3 - t by linarith only [ht1])
    nlinarith only [hj]
  have hK : regularWeight t ∈ Icc (0 : ℝ) 8 := by
    unfold regularWeight
    refine ⟨by positivity, ?_⟩
    simpa using mul_le_mul (show 8 - 2 * t ≤ 8 by linarith only [ht0]) hO.2 hO0.le
      (by norm_num : (0 : ℝ) ≤ 8)
  have hsplit : discount t x - discountCenter s t p =
      singularWeight t * (1 / x - (1 / s + (3 + a) / 6 + ((3 - a) / 6) ^ 2 * s)) +
        regularWeight t * (1 / (1 - x) - 1 - s) := by
    unfold discount discountCenter singularWeight regularWeight
    change _ - ((8 - 2 * t) * t / 4 / s + _ + _ + (8 - 2 * t) * t / 4 * ((3 + a) / 6) +
      s * (_ + (8 - 2 * t) * t / 4 * ((3 - a) / 6) ^ 2)) = _
    field_simp [hx0.ne', hgap0.ne', hs0.ne']
    ring
  refine ⟨hy, ?_⟩
  change |discount t x - discountCenter s t p| ≤ _
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hJ.1, abs_mul, abs_of_nonneg hK.1]
  have hsum := add_le_add
    (mul_le_mul hJ.2 hi (abs_nonneg _) (by norm_num))
    (mul_le_mul hK.2 hreg (abs_nonneg _) (by norm_num))
  exact hsum.trans (by nlinarith only [pow_le_pow_left₀ hs0.le hs' 2])

/-- The first term depending on the share-interval width has a uniform quadratic
remainder at the attained minima, even for arbitrarily small positive widths. -/
theorem weighted_anchor_share_gain_width {q γ t p₁ p₂ : ℝ}
    (hq : 0 < q) (hγ : 0 < γ) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (hp : p₁ < p₂) :
    let cost := fun (p : ℝ) (z : ℝ × ℝ) =>
      weightedCost (q * p) (q * (1 - p)) γ t z.1 z.2
    ∀ {z₁ z₂ : ℝ × ℝ}, z₁ ∈ legalRatios → z₂ ∈ legalRatios →
      IsMinOn (cost p₁) legalRatios z₁ → IsMinOn (cost p₂) legalRatios z₂ →
      let η := (q / γ) ^ ((1 : ℝ) / 3)
      let s := (2 / outer t) ^ ((1 : ℝ) / 3) * η
      let J := (8 - 2 * t) * t / 4
      let K := (8 - 2 * t) * outer t
      let G := (cost p₁ z₁ - cost p₂ z₂) / (q * (p₂ - p₁))
      let midpoint := (p₁ + p₂) / 2
      let R := G - J / s - K - 2 * t * anchor t - J * ((3 + (1 + midpoint) * t / 4) / 6)
      η ≤ 1 / 32 →
        |R - s * (K + J * (((3 - (1 + midpoint) * t / 4) / 6) ^ 2 +
          t ^ 2 * (p₂ - p₁) ^ 2 / 6912))| ≤ 552 * η ^ 2 := by
  intro cost z₁ z₂ hz₁ hz₂ hm₁ hm₂ η s J K G midpoint R hη
  let M (p : ℝ) := sInf (cost p '' legalRatios)
  let D := discountCenter s t 0
  let k := t / 24
  let L := J * k - 2 * s * J * ((3 - t / 4) / 6) * k
  let N := s * J * k ^ 2
  let P (p : ℝ) := D * p + (L / 2) * p ^ 2 + (N / 3) * p ^ 3
  let F (p : ℝ) := M p + q * P p
  let E := 552 * η ^ 2
  let B := |L| / 2 + |N|
  let avg (p r : ℝ) := D + L * ((p + r) / 2) + N * ((p ^ 2 + p * r + r ^ 2) / 3)
  have hη0 : 0 < η := Real.rpow_pos_of_pos (div_pos hq hγ) _
  have hqη : γ * η ^ 3 = q := by
    have heq : η ^ 3 = q / γ := by
      dsimp [η]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hq hγ).le]
      norm_num
    rw [heq, mul_div_cancel₀ _ hγ.ne']
  have hcenter (p : ℝ) : discountCenter s t p = D + L * p + N * p ^ 2 := by
    dsimp [D, L, N, k, J, discountCenter, singularWeight]
    ring
  have hprimitive (p r : ℝ) : P r - P p = (r - p) * avg p r := by
    dsimp only [P, avg]
    ring
  have hwidth (p r : ℝ) : avg p r = discountCenter s t ((p + r) / 2) + N * (r - p) ^ 2 / 12 := by
    rw [hcenter]
    dsimp only [avg]
    ring
  have hcoef {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : L / 2 + N * v ≤ B := by
    have hn : N * v ≤ |N| := calc
      _ ≤ |N| * v := mul_le_mul_of_nonneg_right (le_abs_self _) hv.1
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) hv.2
    unfold B
    linarith only [hn, le_abs_self L]
  have hmin {p : ℝ} {z : ℝ × ℝ} (hz : z ∈ legalRatios)
      (hm : IsMinOn (cost p) legalRatios z) : M p = cost p z := by
    apply IsLeast.csInf_eq
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hm hw
  have hat {p : ℝ} {z : ℝ × ℝ} (hp' : p ∈ Icc (0 : ℝ) 1) (hz : z ∈ legalRatios)
      (hm : IsMinOn (cost p) legalRatios z) :
      z.2 = 1 ∧ |discount t z.1 - discountCenter s t p| ≤ E := by
    have hm' : IsMinOn (allocationCost γ η t p) legalRatios z := by
      unfold allocationCost
      rwa [hqη]
    exact optimizer_discount_error hγ ⟨hη0, hη⟩ ht hp' hz hm'
  have hstep {p r : ℝ} (hp' : p ∈ Icc (0 : ℝ) 1) (hr' : r ∈ Icc (0 : ℝ) 1) (hpr : p < r) :
      |F r - F p| ≤ (r - p) * (q * E + (q * B) * (r - p)) := by
    obtain ⟨x, hx, hmx⟩ := (weighted_anchor_share_gain_sharp hq hγ ht).1 p hp'
    obtain ⟨y, hy, hmy⟩ := (weighted_anchor_share_gain_sharp hq hγ ht).1 r hr'
    change IsMinOn (cost p) legalRatios x at hmx
    change IsMinOn (cost r) legalRatios y at hmy
    obtain ⟨hxy, hdx⟩ := hat hp' hx hmx
    obtain ⟨hyy, hdy⟩ := hat hr' hy hmy
    have hgap := sub_pos.mpr hpr
    have hscale := mul_pos hq hgap
    have hsame {z : ℝ × ℝ} (hz : z ∈ legalRatios) (hy' : z.2 = 1) :
        cost p z - cost r z = q * (r - p) * discount t z.1 := by
      have hx' : z.1 ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.1.trans_le hz.2.2⟩
      dsimp only [cost]
      rw [hy']
      exact endpoint_sub ht hp' hr' hq.le hγ.le hx'
    have hlo : q * (r - p) * discount t x.1 ≤ M p - M r := by
      rw [← hsame hx hxy, hmin hx hmx, hmin hy hmy]
      exact sub_le_sub_left (hmy hx) _
    have hhi : M p - M r ≤ q * (r - p) * discount t y.1 := by
      rw [← hsame hy hyy, hmin hx hmx, hmin hy hmy]
      exact sub_le_sub_right (hmx hy) _
    have hlo' : q * (r - p) * (discountCenter s t p - E) ≤ M p - M r :=
      (mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hdx).1]) hscale.le).trans hlo
    have hhi' : M p - M r ≤ q * (r - p) * (discountCenter s t r + E) :=
      hhi.trans (mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hdy).2]) hscale.le)
    have hleft : avg p r - discountCenter s t p ≤ (r - p) * B := by
      have heq : avg p r - discountCenter s t p =
          (r - p) * (L / 2 + N * ((r + 2 * p) / 3)) := by
        rw [hcenter]
        dsimp only [avg]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hcoef ⟨by linarith only [hp'.1, hr'.1],
        by linarith only [hp'.2, hr'.2]⟩) hgap.le
    have hright : discountCenter s t r - avg p r ≤ (r - p) * B := by
      have heq : discountCenter s t r - avg p r =
          (r - p) * (L / 2 + N * ((2 * r + p) / 3)) := by
        rw [hcenter]
        dsimp only [avg]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hcoef ⟨by linarith only [hp'.1, hr'.1],
        by linarith only [hp'.2, hr'.2]⟩) hgap.le
    have heq : F r - F p = q * ((r - p) * avg p r) - (M p - M r) := by
      dsimp only [F]
      rw [← hprimitive]
      ring
    rw [heq]
    apply abs_le.mpr
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hright hscale.le, hhi'],
      by nlinarith only [mul_le_mul_of_nonneg_left hleft hscale.le, hlo']⟩
  have htotal := abs_sub_le_of_quadratic_error hstep hp₁ hp₂ hp
  have hscale : 0 < q * (p₂ - p₁) := mul_pos hq (sub_pos.mpr hp)
  have heq : F p₂ - F p₁ = -(q * (p₂ - p₁)) * (G - avg p₁ p₂) := by
    have hG : G * (q * (p₂ - p₁)) = cost p₁ z₁ - cost p₂ z₂ :=
      div_mul_cancel₀ _ hscale.ne'
    calc
      F p₂ - F p₁ = q * (P p₂ - P p₁) - (M p₁ - M p₂) := by dsimp only [F]; ring
      _ = _ := by rw [hprimitive, hmin hz₁ hm₁, hmin hz₂ hm₂, ← hG]; ring
  have hresult : |G - avg p₁ p₂| ≤ E := by
    apply (mul_le_mul_iff_of_pos_left hscale).1
    calc
      _ = |F p₂ - F p₁| := by rw [heq, abs_mul, abs_neg, abs_of_pos hscale]
      _ ≤ _ := htotal.trans_eq (by ring)
  rw [hwidth] at hresult
  convert hresult using 2
  dsimp [R, E, N, k, J, K, discountCenter, singularWeight, regularWeight, midpoint]
  ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceWidth
