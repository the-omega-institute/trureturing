/- GID: D5/S3/Analytic/ShiftedXiPoisson/MultiplicityMomentStability
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/MultiplicityMomentStability
   mirror-E: none(waiver:analytic-stability-estimate-without-executable-mirror)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal]
   utility: none
   digest: Logarithmic stability for Nyman multiplicity recovery under a higher moment bound. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
import D5.S3.Analytic.Interpolation.UniformCoefficientBudget
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentStability

open MeasureTheory Set Filter Polynomial Polynomial.Chebyshev
open Finset (range)
open scoped BigOperators Interval Topology
open D5.S3.Analytic.Interpolation.UniformCoefficientBudget
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples (depth)

private theorem abel_integral_budget (g : ℝ → ℝ) {a b z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z)
    (hg : Measurable g) (hnoise : ∀ r ∈ Ioo 0 z, |g r| ≤ a)
    (hlinear : ∀ r ∈ Ioo 0 z, |g r| ≤ b * r) :
    IntegrableOn (fun r => (g r / r) / Real.sqrt (z - r)) (Ioo 0 z) ∧
    |∫ r in Ioo 0 z, (g r / r) / Real.sqrt (z - r)| ≤
      Real.sqrt (a * b) * Real.pi := by
  obtain ⟨hi, he⟩ := sectionKernel_normalized hz
  have hmajor (r : ℝ) (hr : r ∈ Ioo 0 z) :
      ‖(g r / r) / Real.sqrt (z - r)‖ ≤ Real.sqrt (a * b) * sectionKernel 0 z r := by
    have hrs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr.1
    have hzs : 0 < Real.sqrt (z - r) := Real.sqrt_pos.mpr (sub_pos.mpr hr.2)
    have hsq : |g r| * |g r| ≤ (a * b) * r := by
      rw [mul_assoc]
      exact mul_le_mul (hnoise r hr) (hlinear r hr) (abs_nonneg _) ha
    have hpoint := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul_self (abs_nonneg _), Real.sqrt_mul (mul_nonneg ha hb)] at hpoint
    have hden := mul_pos hr.1 hzs
    rw [Real.norm_eq_abs, div_div, abs_div, abs_of_pos hden,
      sectionKernel, sub_zero, ← div_eq_mul_inv]
    calc
      _ ≤ (Real.sqrt (a * b) * Real.sqrt r) / (r * Real.sqrt (z - r)) :=
        div_le_div_of_nonneg_right hpoint hden.le
      _ = _ := by
        apply (div_eq_div_iff hden.ne' (mul_pos hrs hzs).ne').mpr
        calc
          _ = Real.sqrt (a * b) * (Real.sqrt r)^2 * Real.sqrt (z - r) := by ring
          _ = _ := by rw [Real.sq_sqrt hr.1.le]; ring
  have hae : ∀ᵐ r ∂volume.restrict (Ioo 0 z),
      ‖(g r / r) / Real.sqrt (z - r)‖ ≤ Real.sqrt (a * b) * sectionKernel 0 z r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hmajor r hr
  have hd := hi.const_mul (Real.sqrt (a * b))
  refine ⟨hd.mono' ((hg.div measurable_id).div (by fun_prop)).aestronglyMeasurable hae, ?_⟩
  have h := norm_integral_le_of_norm_le hd hae
  rw [Real.norm_eq_abs, integral_const_mul, he] at h
  exact h



private theorem profile_difference_bound {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (n + 1 : ℝ) * w n))
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |multiplicityProfile w x - multiplicityProfile w y| ≤
      |x - y| * ∑' n : ℕ, (n + 1 : ℝ) * w n := by
  have hmass : Summable w := Summable.of_nonneg_of_le hw
    (fun n => by
      have hn : 1 ≤ (n + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg n)
      simpa using mul_le_mul_of_nonneg_right hn (hw n)) hs
  have hterm {z : ℝ} (hz : z ∈ Icc 0 1) :
      Summable (fun n : ℕ => w n * (1 - (1 - z) ^ (n + 1))) := by
    have hz₀ : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
    have hz₁ : 1 - z ≤ 1 := by linarith [hz.1]
    exact Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hw n) (sub_nonneg.mpr (pow_le_one₀ hz₀ hz₁)))
      (fun n => mul_le_of_le_one_right (hw n) (sub_le_self _ (pow_nonneg hz₀ _))) hmass
  let f (n : ℕ) := w n * (1 - (1 - x) ^ (n + 1)) - w n * (1 - (1 - y) ^ (n + 1))
  have hb (n : ℕ) : |f n| ≤ |x - y| * ((n + 1 : ℝ) * w n) := by
    have hmax : max |1 - x| |1 - y| ≤ 1 :=
      max_le (abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)
        (abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    have hpow := abs_pow_sub_pow_le (a := 1 - y) (b := 1 - x) (n := n + 1)
    rw [show 1 - y - (1 - x) = x - y by ring, Nat.cast_succ] at hpow
    have hpow' : |(1 - y) ^ (n + 1) - (1 - x) ^ (n + 1)| ≤
        |x - y| * (n + 1 : ℝ) := by
      refine hpow.trans (mul_le_of_le_one_right (by positivity) ?_)
      exact pow_le_one₀ ((abs_nonneg _).trans (le_max_left _ _)) (by simpa only [max_comm] using hmax)
    dsimp [f]
    rw [← mul_sub, show (1 - (1 - x)^ (n + 1)) - (1 - (1 - y)^ (n + 1)) =
        (1 - y) ^ (n + 1) - (1 - x) ^ (n + 1) by ring, abs_mul, abs_of_nonneg (hw n)]
    calc
      _ ≤ w n * (|x - y| * (n + 1 : ℝ)) := mul_le_mul_of_nonneg_left hpow' (hw n)
      _ = _ := by ring
  unfold multiplicityProfile
  rw [← (hterm hx).tsum_sub (hterm hy)]
  have habs : Summable (fun n => |f n|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hb (hs.mul_left _)
  calc
    |∑' n, f n| ≤ ∑' n, |f n| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using habs))
    _ ≤ ∑' n : ℕ, |x - y| * ((n + 1 : ℝ) * w n) :=
      habs.tsum_le_tsum hb (hs.mul_left _)
    _ = _ := tsum_mul_left



private noncomputable def deficit (w : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∫ u : ℝ, multiplicityProfile w (r / (1 + u ^ 2))

private theorem deficit_noise_bound (w v : ℕ → ℝ) {δ : ℝ}
    (hnoise : ∀ k ∈ Icc (0 : ℝ) 1,
      |multiplicityCoefficient w k - multiplicityCoefficient v k| ≤ δ)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    |deficit w r - deficit v r| ≤ 2 * δ := by
  have h0 (u : ℕ → ℝ) : deficit u 0 = 0 := by simp [deficit, multiplicityProfile]
  have heq (u : ℕ → ℝ) (k : ℝ) : multiplicityCoefficient u k =
      4 * Real.pi * (∑' n : ℕ, (n + 1 : ℝ) * u n) - (1 + k) * deficit u (depth k) := rfl
  have hm := hnoise 0 (by norm_num)
  simp only [heq, show depth 0 = 0 by norm_num [depth], h0, mul_zero, sub_zero] at hm
  have hd : ContinuousOn depth (Icc 0 1) := by
    intro k hk
    have hk₀ := hk.1
    unfold depth
    exact (continuousAt_const.mul continuousAt_id |>.div
      ((continuousAt_const.add continuousAt_id).pow 2)
      (by positivity : (1 + k) ^ 2 ≠ 0)).continuousWithinAt
  have hs : Icc (0 : ℝ) 1 ⊆ depth '' Icc 0 1 := by
    simpa only [show depth 0 = 0 by norm_num [depth], show depth 1 = 1 by norm_num [depth] ]
      using intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hd
  obtain ⟨k, hk, rfl⟩ := hs hr
  let momentDiff := 4 * Real.pi * (∑' n : ℕ, (n + 1 : ℝ) * w n) -
    4 * Real.pi * (∑' n : ℕ, (n + 1 : ℝ) * v n)
  let coefficientDiff := multiplicityCoefficient w k - multiplicityCoefficient v k
  have hc : |coefficientDiff| ≤ δ := hnoise k hk
  have hdpos : 0 ≤ 1 + k := by linarith [hk.1]
  have hde : (1 + k) * (deficit w (depth k) - deficit v (depth k)) =
      momentDiff - coefficientDiff := by simp only [momentDiff, coefficientDiff, heq]; ring
  calc
    _ ≤ (1 + k) * |deficit w (depth k) - deficit v (depth k)| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith [hk.1])
    _ = |momentDiff - coefficientDiff| := by rw [← abs_of_nonneg hdpos, ← abs_mul, hde]
    _ ≤ |momentDiff| + |coefficientDiff| := abs_sub _ _
    _ ≤ 2 * δ := by change |momentDiff| ≤ δ at hm; linarith

private theorem deficit_bound {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (n + 1 : ℝ) * w n)) {r : ℝ} (hr : r ∈ Icc 0 1) :
    |deficit w r| ≤ r * (∑' n : ℕ, (n + 1 : ℝ) * w n) * Real.pi := by
  let b := r * (∑' n : ℕ, (n + 1 : ℝ) * w n)
  have he (u : ℝ) : ‖multiplicityProfile w (r / (1 + u ^ 2))‖ ≤ b * (1 + u ^ 2)⁻¹ := by
    have hden : 0 < 1 + u ^ 2 := by positivity
    have hpoint := multiplicityProfile_bounds hw hs
      (y := r / (1 + u ^ 2))
      ⟨div_nonneg hr.1 hden.le, (div_le_iff₀ hden).2 (by nlinarith [hr.2, sq_nonneg u])⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hpoint.1]
    exact hpoint.2.trans_eq (by dsimp [b]; rw [div_eq_mul_inv]; ring)
  have h := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul b)
    (Filter.Eventually.of_forall he)
  simpa only [deficit, Real.norm_eq_abs, integral_const_mul, integral_univ_inv_one_add_sq, b] using h


private theorem deficit_measurable (w : ℕ → ℝ) : Measurable (deficit w) := by
  unfold deficit
  have hm : Measurable (fun p : ℝ × ℝ =>
      multiplicityProfile w (p.1 / (1 + p.2 ^ 2))) := by
    unfold multiplicityProfile
    exact Measurable.tsum fun n => by fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private theorem primitive_noise_bound {w v : ℕ → ℝ} {δ z : ℝ}
    (hw : ∀ n, 0 ≤ w n) (hv : ∀ n, 0 ≤ v n)
    (hsw : Summable (fun n : ℕ => (n + 1 : ℝ) * w n))
    (hsv : Summable (fun n : ℕ => (n + 1 : ℝ) * v n))
    (hδ : 0 ≤ δ) (hz : 0 < z) (hz₁ : z ≤ 1)
    (hnoise : ∀ k ∈ Icc (0 : ℝ) 1,
      |multiplicityCoefficient w k - multiplicityCoefficient v k| ≤ δ) :
    |(∫ y in Ioo 0 z, multiplicityProfile w y * y ^ (-3 / 2 : ℝ)) -
      (∫ y in Ioo 0 z, multiplicityProfile v y * y ^ (-3 / 2 : ℝ))| ≤
        Real.sqrt ((2 * δ) *
          (((∑' n : ℕ, (n + 1 : ℝ) * w n) + (∑' n : ℕ, (n + 1 : ℝ) * v n)) * Real.pi)) := by
  let M (u : ℕ → ℝ) := ∑' n : ℕ, (n + 1 : ℝ) * u n
  have hm (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) : 0 ≤ M u :=
    tsum_nonneg fun n => mul_nonneg (by positivity) (hu n)
  have hdom (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
      (hsu : Summable (fun n : ℕ => (n + 1 : ℝ) * u n)) :
      ∀ r ∈ Ioo 0 z, |deficit u r| ≤ (M u * Real.pi) * r := by
    intro r hr
    exact (deficit_bound hu hsu ⟨hr.1.le, hr.2.le.trans hz₁⟩).trans_eq (by dsimp [M]; ring)
  have hi (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
      (hsu : Summable (fun n : ℕ => (n + 1 : ℝ) * u n)) :
      IntegrableOn (fun r => (deficit u r / r) / Real.sqrt (z - r)) (Ioo 0 z) := by
    have hn := mul_nonneg (hm u hu) Real.pi_pos.le
    exact (abel_integral_budget (deficit u) hn hn hz (deficit_measurable u)
      (fun r hr => (hdom u hu hsu r hr).trans
        (mul_le_of_le_one_right hn (hr.2.le.trans hz₁)))
      (hdom u hu hsu)).1
  let b := (M w + M v) * Real.pi
  have hb : 0 ≤ b :=
    mul_nonneg (add_nonneg (hm w hw) (hm v hv)) Real.pi_pos.le
  have hdiff : ∀ r ∈ Ioo 0 z, |deficit w r - deficit v r| ≤ b * r := by
    intro r hr
    calc
      _ ≤ |deficit w r| + |deficit v r| := abs_sub _ _
      _ ≤ M w * Real.pi * r + M v * Real.pi * r :=
        add_le_add (hdom w hw hsw r hr) (hdom v hv hsv r hr)
      _ = _ := by dsimp [b]; ring
  have h := (abel_integral_budget (fun r => deficit w r - deficit v r)
    (by linarith : 0 ≤ 2 * δ) hb hz ((deficit_measurable w).sub (deficit_measurable v))
    (fun r hr => deficit_noise_bound w v hnoise ⟨hr.1.le, hr.2.le.trans hz₁⟩) hdiff).2
  simp only [sub_div] at h
  rw [integral_sub (hi w hw hsw) (hi v hv hsv)] at h
  change |(∫ r in Ioo 0 z, ((∫ u : ℝ, multiplicityProfile w (r / (1 + u ^ 2))) / r) /
      Real.sqrt (z - r)) - (∫ r in Ioo 0 z, ((∫ u : ℝ, multiplicityProfile v (r / (1 + u ^ 2))) / r) /
      Real.sqrt (z - r))| ≤ _ at h
  rw [profile_integral_abel_composition w hw hsw hz hz₁,
    profile_integral_abel_composition v hv hsv hz hz₁,
    ← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at h
  exact le_of_mul_le_mul_left (h.trans_eq (mul_comm _ _)) Real.pi_pos



private theorem endpoint_by_weighted_average
    {f w : ℝ → ℝ} {a b h e : ℝ} (hab : a < b) (he : 0 ≤ e)
    (hw : ContinuousOn w (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hweight : ∀ y ∈ Icc a b, 1 ≤ w y)
    (hvariation : ∀ y ∈ Icc a b, |f b - f y| ≤ h)
    (hdata : |∫ y in a..b, f y * w y| ≤ e) :
    |f b| ≤ e / (b - a) + h := by
  let W := ∫ y in a..b, w y
  have hwi := hw.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hW : b - a ≤ W := by
    have h := intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_const : IntervalIntegrable (fun _ => (1 : ℝ)) volume a b)
      hwi hweight
    simpa [W] using h
  have hWpos : 0 < W := (sub_pos.mpr hab).trans_le hW
  let err (y : ℝ) := (f b - f y) * w y
  have herr : ContinuousOn err (Icc a b) := (continuousOn_const.sub hf).mul hw
  have hfw : IntervalIntegrable (fun y => f y * w y) volume a b :=
    (hf.mul hw).intervalIntegrable_of_Icc hab.le
  have heq : f b * W = (∫ y in a..b, f y * w y) + ∫ y in a..b, err y := by
    have hErrEq : err = fun y => f b * w y - f y * w y := by
      funext y
      exact sub_mul _ _ _
    rw [hErrEq, intervalIntegral.integral_sub (hwi.const_mul (f b)) hfw,
      intervalIntegral.integral_const_mul]
    dsimp only [W]
    ring
  have herror : |∫ y in a..b, err y| ≤ h * W := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab.le).trans ?_
    change _ ≤ h * ∫ y in a..b, w y
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab.le
      (herr.abs.intervalIntegrable_of_Icc hab.le) (hwi.const_mul h)
    intro y hy
    have hy₀ : 0 ≤ w y := zero_le_one.trans (hweight y hy)
    change |(f b - f y) * w y| ≤ h * w y
    rw [abs_mul, abs_of_nonneg hy₀]
    exact mul_le_mul_of_nonneg_right (hvariation y hy) hy₀
  have hprod : |f b| * W ≤ e + h * W := by
    calc
      |f b| * W = |f b * W| := by rw [abs_mul, abs_of_pos hWpos]
      _ = _ := congrArg abs heq
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hdata herror)
  have hprod' : |f b| * W ≤ (e / (b - a) + h) * W := by
    refine hprod.trans ?_
    rw [add_mul]
    apply add_le_add_left
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sub_pos.mpr hab)).mpr (mul_le_mul_of_nonneg_left hW he)
  exact le_of_mul_le_mul_right hprod' hWpos


private theorem profile_noise_bound {w v : ℕ → ℝ} {δ z h : ℝ}
    (hw : ∀ n, 0 ≤ w n) (hv : ∀ n, 0 ≤ v n)
    (hsw : Summable (fun n : ℕ => (n + 1 : ℝ) * w n))
    (hsv : Summable (fun n : ℕ => (n + 1 : ℝ) * v n))
    (hδ : 0 ≤ δ) (hz : z ≤ 1) (hh : 0 < h) (hzl : h < z)
    (hnoise : ∀ k ∈ Icc (0 : ℝ) 1,
      |multiplicityCoefficient w k - multiplicityCoefficient v k| ≤ δ) :
    |multiplicityProfile w z - multiplicityProfile v z| ≤
      let M := (∑' n : ℕ, (n + 1 : ℝ) * w n) + (∑' n : ℕ, (n + 1 : ℝ) * v n)
      2 * Real.sqrt (2 * δ * (M * Real.pi)) / h + h * M := by
  let a := z - h
  let M := (∑' n : ℕ, (n + 1 : ℝ) * w n) + (∑' n : ℕ, (n + 1 : ℝ) * v n)
  let B := Real.sqrt (2 * δ * (M * Real.pi))
  let f (y : ℝ) := multiplicityProfile w y - multiplicityProfile v y
  let weight (y : ℝ) := y ^ (-3 / 2 : ℝ)
  have ha : 0 < a := sub_pos.mpr hzl
  have haz : a < z := by dsimp [a]; linarith
  have hs : Icc a z ⊆ Icc 0 1 := fun y hy => ⟨ha.le.trans hy.1, hy.2.trans hz⟩
  have hf : ContinuousOn f (Icc a z) :=
    (((profile_regular hw hsw).1).sub (profile_regular hv hsv).1).mono hs
  have hweight : ContinuousOn weight (Icc a z) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (ha.trans_le hy.1).ne')
  have hnonneg (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) :
      0 ≤ ∑' n : ℕ, (n + 1 : ℝ) * u n :=
    tsum_nonneg fun n => mul_nonneg (by positivity) (hu n)
  have hM : 0 ≤ M := add_nonneg (hnonneg w hw) (hnonneg v hv)
  have hvar : ∀ y ∈ Icc a z, |f z - f y| ≤ h * M := by
    intro y hy
    have hwv := profile_difference_bound hw hsw (hs ⟨haz.le, le_rfl⟩) (hs hy)
    have hvv := profile_difference_bound hv hsv (hs ⟨haz.le, le_rfl⟩) (hs hy)
    have he : f z - f y = (multiplicityProfile w z - multiplicityProfile w y) -
        (multiplicityProfile v z - multiplicityProfile v y) := by dsimp [f]; ring
    rw [he]
    calc
      _ ≤ |multiplicityProfile w z - multiplicityProfile w y| +
          |multiplicityProfile v z - multiplicityProfile v y| := abs_sub _ _
      _ ≤ |z - y| * M := by dsimp [M]; rw [mul_add]; exact add_le_add hwv hvv
      _ ≤ h * M := by
        rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
        exact mul_le_mul_of_nonneg_right (by dsimp [a] at hy; linarith [hy.1]) hM
  have hfirst (x : ℝ) (hx : x ∈ Ioc 0 1) :
      |∫ y in 0..x, f y * weight y| ≤ B := by
    have hw' := (profile_regular hw hsw).2 x ⟨hx.1.le, hx.2⟩
    have hv' := (profile_regular hv hsv).2 x ⟨hx.1.le, hx.2⟩
    simp only [f, weight, sub_mul]
    rw [intervalIntegral.integral_sub hw' hv', intervalIntegral.integral_of_le hx.1.le,
      intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact primitive_noise_bound hw hv hsw hsv hδ hx.1 hx.2 hnoise
  have h0 : IntervalIntegrable (fun y => f y * weight y) volume 0 a := by
    simpa only [f, weight, sub_mul] using
      ((profile_regular hw hsw).2 a ⟨ha.le, haz.le.trans hz⟩).sub
        ((profile_regular hv hsv).2 a ⟨ha.le, haz.le.trans hz⟩)
  have hazint : IntervalIntegrable (fun y => f y * weight y) volume a z :=
    (hf.mul hweight).intervalIntegrable_of_Icc haz.le
  have hhint : |∫ y in a..z, f y * weight y| ≤ 2 * B := by
    have hsum := intervalIntegral.integral_add_adjacent_intervals h0 hazint
    have he : (∫ y in a..z, f y * weight y) =
        (∫ y in 0..z, f y * weight y) - (∫ y in 0..a, f y * weight y) := by linarith
    rw [he, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hfirst z ⟨ha.trans haz, hz⟩)
      (hfirst a ⟨ha, haz.le.trans hz⟩))
  have havg := endpoint_by_weighted_average haz (show 0 ≤ 2 * B by dsimp [B]; positivity)
    hweight hf (fun y hy => Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (ha.trans_le hy.1) (hy.2.trans hz) (by norm_num)) hvar hhint
  rw [show z - a = h by dsimp [a]; ring] at havg
  exact havg

private theorem coeffL1_neg_eq (p : ℝ[X]) : coeffL1 (-p) = coeffL1 p := by
  simpa using coeffL1_C_mul (-1) p

private theorem shifted_T_budget (n : ℕ) :
    coeffL1 (taylor 1 (T ℝ (n : ℤ))) ≤ (5 : ℝ) ^ n := by
  have hshift : coeffL1 (X + C (1 : ℝ)) = 2 := by
    convert coeffL1_X_sub_C (-1) using 1 <;> norm_num
  induction n using Nat.twoStepInduction with
  | zero =>
      rw [Nat.cast_zero, T_zero, taylor_one, pow_zero]
      change (C (1 : ℝ)).sum (fun _ a => |a|) ≤ 1
      rw [Polynomial.sum_C_index (by simp)]
      norm_num
  | one =>
      rw [Nat.cast_one, T_one, taylor_X, hshift, pow_one]
      norm_num
  | more n hn hs =>
      have hT : taylor 1 (T ℝ ((n + 2 : ℕ) : ℤ)) =
          C 2 * (X + C 1) * taylor 1 (T ℝ ((n + 1 : ℕ) : ℤ)) -
            taylor 1 (T ℝ (n : ℤ)) := by
        push_cast
        rw [T_add_two]
        simp [taylor_mul, taylor_X, ← C_ofNat]
      have hmul : coeffL1 (C 2 * (X + C 1) *
          taylor 1 (T ℝ ((n + 1 : ℕ) : ℤ))) ≤ 4 * (5 : ℝ) ^ (n + 1) := by
        rw [mul_assoc, coeffL1_C_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        refine (mul_le_mul_of_nonneg_left (coeffL1_mul_le (X + C 1) _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
        rw [hshift, ← mul_assoc]
        have hc := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)
        norm_num at *
        exact hc
      rw [hT, sub_eq_add_neg]
      refine (coeffL1_add_le _ _).trans ?_
      rw [coeffL1_neg_eq]
      refine (add_le_add hmul hn).trans ?_
      simp only [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) n]


private theorem abs_coeff_le_coeffL1 (p : ℝ[X]) (m : ℕ) :
    |p.coeff m| ≤ coeffL1 p := by
  by_cases h : m ∈ p.support
  · exact Finset.single_le_sum (fun k _ => abs_nonneg (p.coeff k)) h
  · rw [notMem_support_iff.mp h, abs_zero]
    exact Finset.sum_nonneg (fun k _ => abs_nonneg (p.coeff k))

private theorem taylor_at_one_derivative (p : ℝ[X]) (k : ℕ) :
    (derivative^[k] p).eval 1 = (k.factorial : ℝ) * (taylor 1 p).coeff k := by
  rw [← factorial_smul_hasseDeriv, taylor_coeff]
  simp

private theorem normalized_endpoint_budget (p : ℝ[X]) {n : ℕ}
    (hdegree : p.degree ≤ n)
    (hbound : ∀ x ∈ Set.Icc (-1) 1, |p.eval x| ≤ 1)
    (k : ℕ) :
    |(taylor 1 p).coeff k| ≤ (5 : ℝ) ^ n := by
  have hpos := eval_iterate_derivative_le_of_forall_abs_le_one
    (k := k) (x := 1) le_rfl hdegree hbound
  have hneg := eval_iterate_derivative_le_of_forall_abs_le_one
    (k := k) (x := 1) le_rfl (P := -p) (by simpa using hdegree)
    (by simpa using hbound)
  rw [taylor_at_one_derivative, taylor_at_one_derivative] at hpos hneg
  simp only [map_neg, coeff_neg] at hneg
  have hfactorial : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h := abs_le.mpr ⟨by linarith [le_of_mul_le_mul_left hneg hfactorial],
    le_of_mul_le_mul_left hpos hfactorial⟩
  exact h.trans ((le_abs_self _).trans
    ((abs_coeff_le_coeffL1 _ _).trans (shifted_T_budget n)))


private theorem short_interval_budget (p : ℝ[X]) {n : ℕ} {τ ε : ℝ}
    (hdegree : p.natDegree ≤ n) (hτ : 0 < τ) (hε : 0 < ε)
    (hbound : ∀ x ∈ Set.Icc 0 τ, |p.eval x| ≤ ε)
    (k : ℕ) :
    |p.coeff k| * (τ / 2) ^ k ≤ ε * (5 : ℝ) ^ n := by
  let affine : ℝ[X] := C (-τ / 2) * (X - C 1)
  let q := C ε⁻¹ * p.comp affine
  have haDegree : affine.natDegree ≤ 1 := by
    dsimp [affine]
    exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add, natDegree_X_sub_C])
  have hnat : q.natDegree ≤ n := by
    dsimp [q]
    calc
      _ ≤ (C ε⁻¹ : ℝ[X]).natDegree + (p.comp affine).natDegree := natDegree_mul_le
      _ ≤ n := by
        rw [natDegree_C, zero_add]
        exact natDegree_comp_le.trans ((Nat.mul_le_mul hdegree haDegree).trans_eq (Nat.mul_one _))
  have hb : ∀ x ∈ Set.Icc (-1) 1, |q.eval x| ≤ 1 := by
    intro x hx
    have hax : affine.eval x ∈ Set.Icc 0 τ := by
      change -1 ≤ x ∧ x ≤ 1 at hx
      simp [affine]
      constructor <;> nlinarith [hτ.le, mul_nonneg hτ.le (sub_nonneg.mpr hx.2),
        mul_nonneg hτ.le (add_nonneg (by linarith : 0 ≤ x + 1) (show (0 : ℝ) ≤ 0 by rfl))]
    simp only [q, eval_mul, eval_C, eval_comp, abs_mul, abs_inv, abs_of_pos hε]
    calc
      ε⁻¹ * |p.eval (affine.eval x)| ≤ ε⁻¹ * ε :=
        mul_le_mul_of_nonneg_left (hbound _ hax) (inv_nonneg.mpr hε.le)
      _ = 1 := inv_mul_cancel₀ hε.ne'
  have htaylor : taylor 1 q = C ε⁻¹ * p.comp (C (-τ / 2) * X) := by
    have ha : affine.comp (X + C 1) = C (-τ / 2) * X := by
      simp [affine, mul_comp, sub_comp]
    rw [show q = C ε⁻¹ * p.comp affine by rfl, taylor_apply, mul_comp, C_comp, comp_assoc, ha]
  have h := normalized_endpoint_budget q
    (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hnat)) hb k
  rw [htaylor, coeff_C_mul, comp_C_mul_X_coeff, abs_mul, abs_mul,
    abs_inv, abs_of_pos hε, abs_pow, show |-τ / 2| = τ / 2 by
      rw [abs_div, abs_neg, abs_of_pos hτ, abs_of_pos (by norm_num : (0 : ℝ) < 2)] ] at h
  exact (inv_mul_le_iff₀ hε).mp h

private def truncatedSeries (d : ℕ → ℝ) (N : ℕ) : ℝ[X] :=
  ∑ n ∈ range N, monomial (n + 1) (d n)

private theorem truncatedSeries_coeff (d : ℕ → ℝ) {N n : ℕ} (hn : n < N) :
    (truncatedSeries d N).coeff (n + 1) = d n := by
  unfold truncatedSeries
  rw [finsetSum_coeff, Finset.sum_eq_single n]
  · simp
  · intro m _ hm
    simp [coeff_monomial, hm]
  · exact fun h => (h (Finset.mem_range.mpr hn)).elim

private theorem truncatedSeries_degree (d : ℕ → ℝ) (N : ℕ) :
    (truncatedSeries d N).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro n hn
  exact (natDegree_monomial_le _).trans (Finset.mem_range.mp hn)

private theorem truncatedSeries_eval_bound (d : ℕ → ℝ) (N : ℕ)
    (hs : Summable (fun n => |d n|)) (hd : ∑' n, |d n| ≤ 4)
    {t τ ε : ℝ} (ht : 0 ≤ t) (htt : t ≤ τ) (hτ : τ ≤ 1)
    (hdata : |∑' n, d n * t ^ (n + 1)| ≤ ε) :
    |(truncatedSeries d N).eval t| ≤ ε + 4 * τ ^ (N + 1) := by
  let f (n : ℕ) := d n * t ^ (n + 1)
  have hfsabs : Summable (fun n => |f n|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hs
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht (htt.trans hτ))
  have hfs : Summable f := hfsabs.of_abs
  have ht_abs : Summable (fun n => |f (n + N)|) :=
    (summable_nat_add_iff N).mpr hfsabs
  have hd_abs : Summable (fun n => |d (n + N)|) :=
    (summable_nat_add_iff N).mpr hs
  have hpoint (n : ℕ) : |f (n + N)| ≤ τ ^ (N + 1) * |d (n + N)| := by
    have hpow : t ^ (n + N + 1) ≤ τ ^ (N + 1) :=
      (pow_le_pow_of_le_one ht (htt.trans hτ) (by omega)).trans
        (pow_le_pow_left₀ ht htt _)
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht _), mul_comm]
    exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  have hshift : (∑' n, |d (n + N)|) ≤ 4 := by
    have hh := hs.sum_add_tsum_nat_add N
    have hpos : 0 ≤ ∑ n ∈ range N, |d n| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have htail : |∑' n, f (n + N)| ≤ 4 * τ ^ (N + 1) := by
    calc
      _ ≤ ∑' n, |f (n + N)| := by
        simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm
          (f := fun n => f (n + N)) (by simpa only [Real.norm_eq_abs] using ht_abs))
      _ ≤ ∑' n, τ ^ (N + 1) * |d (n + N)| :=
        ht_abs.tsum_le_tsum hpoint (hd_abs.mul_left _)
      _ ≤ _ := by
        rw [tsum_mul_left, mul_comm 4]
        exact mul_le_mul_of_nonneg_left hshift (pow_nonneg (ht.trans htt) _)
  have heval : (truncatedSeries d N).eval t = ∑ n ∈ range N, f n := by
    simp [truncatedSeries, f, eval_finsetSum, eval_monomial]
  have hdecomp := hfs.sum_add_tsum_nat_add N
  rw [heval, show (∑ n ∈ range N, f n) = (∑' n, f n) - ∑' n, f (n + N) by linarith]
  exact (abs_sub _ _).trans (add_le_add hdata htail)


private theorem weighted_distance_bound (d : ℕ → ℝ) {q N : ℕ}
    (hq : 1 ≤ q)
    (hs : Summable (fun n : ℕ => (n + 1 : ℝ)^q * |d n|))
    (hM : ∑' n : ℕ, (n + 1 : ℝ)^q * |d n| ≤ 4)
    {B : ℝ} (hsmall : ∀ n < N, |d n| ≤ B) :
    (∑' n : ℕ, (n + 1 : ℝ) * |d n|) ≤
      (N : ℝ)^2 * B + 4 / (N + 1 : ℝ)^(q - 1) := by
  let heavy (n : ℕ) := (n + 1 : ℝ)^q * |d n|
  let light (n : ℕ) := (n + 1 : ℝ) * |d n|
  have hbase (n : ℕ) : 1 ≤ (n + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hlight : Summable light := by
    refine Summable.of_nonneg_of_le (fun n => by dsimp [light]; positivity) (fun n => ?_) hs
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (hbase n) hq)
      (abs_nonneg _)
  have hfinite : (∑ n ∈ range N, light n) ≤ (N : ℝ)^2 * B := by
    calc
      _ ≤ ∑ n ∈ range N, (N : ℝ) * B := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnlt := Finset.mem_range.mp hn
        exact mul_le_mul (by exact_mod_cast hnlt)
          (hsmall n hnlt) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by simp [pow_two, mul_assoc]
  let denom := (N + 1 : ℝ) ^ (q - 1)
  have hden : 0 < denom := by dsimp [denom]; positivity
  have htailpoint (n : ℕ) : light (n + N) ≤ denom⁻¹ * heavy (n + N) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hden]
    have hstep : (N + 1 : ℝ) ≤ (↑(n + N) + 1 : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow := pow_le_pow_left₀ (show 0 ≤ (N + 1 : ℝ) by positivity) hstep (q - 1)
    calc
      _ ≤ light (n + N) * (↑(n + N) + 1 : ℝ) ^ (q - 1) :=
        mul_le_mul_of_nonneg_left hpow (by dsimp [light]; positivity)
      _ = _ := by
        dsimp [light, heavy]
        conv_rhs => rw [show q = 1 + (q - 1) by omega, pow_add, pow_one]
        ring
  have hheavy : Summable (fun n => heavy (n + N)) := (summable_nat_add_iff N).mpr hs
  have hlight' : Summable (fun n => light (n + N)) := (summable_nat_add_iff N).mpr hlight
  have htailmass : (∑' n, heavy (n + N)) ≤ 4 := by
    have he := hs.sum_add_tsum_nat_add N
    change (∑ n ∈ range N, heavy n) + ∑' n, heavy (n + N) = ∑' n, heavy n at he
    have hp : 0 ≤ ∑ n ∈ range N, heavy n := Finset.sum_nonneg fun n _ => by dsimp [heavy]; positivity
    change (∑' n, heavy n) ≤ 4 at hM
    linarith
  have htail : (∑' n, light (n + N)) ≤ 4 / denom := by
    calc
      _ ≤ ∑' n, denom⁻¹ * heavy (n + N) :=
        hlight'.tsum_le_tsum htailpoint (hheavy.mul_left _)
      _ ≤ _ := by
        rw [tsum_mul_left, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left htailmass (inv_nonneg.mpr hden.le)
  exact (hlight.sum_add_tsum_nat_add N).symm.le.trans (add_le_add hfinite htail)



private theorem weight_power_series_eq {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : Summable w)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∑' n : ℕ, w n * t ^ (n + 1)) = multiplicityProfile w 1 - multiplicityProfile w (1 - t) := by
  have hp : Summable (fun n : ℕ => w n * t ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (pow_nonneg ht _))
      (fun n => mul_le_of_le_one_right (hw n) (pow_le_one₀ ht ht₁)) hs
  have hOne : multiplicityProfile w 1 = ∑' n, w n := by
    simp [multiplicityProfile, pow_succ]
  rw [hOne]
  unfold multiplicityProfile
  simp_rw [sub_sub_cancel, mul_sub, mul_one]
  rw [hs.tsum_sub hp]
  ring

private theorem signed_power_series_budget {w v : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hv : ∀ n, 0 ≤ v n) (hsw : Summable w) (hsv : Summable v)
    (hMass : (∑' n, w n) + (∑' n, v n) ≤ 4) :
    (Summable fun n => |w n - v n|) ∧ (∑' n, |w n - v n|) ≤ 4 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑' n, (w n - v n) * t ^ (n + 1)) =
        (multiplicityProfile w 1 - multiplicityProfile v 1) -
          (multiplicityProfile w (1 - t) - multiplicityProfile v (1 - t)) := by
  have habs (n : ℕ) : |w n - v n| ≤ w n + v n := by
    simpa only [abs_of_nonneg (hw n), abs_of_nonneg (hv n)] using abs_sub (w n) (v n)
  have hsabs := Summable.of_nonneg_of_le (fun n => abs_nonneg (w n - v n)) habs (hsw.add hsv)
  refine ⟨hsabs, (hsabs.tsum_le_tsum habs (hsw.add hsv)).trans ?_, ?_⟩
  · rwa [hsw.tsum_add hsv]
  · intro t ht
    have hpow (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hs : Summable u) :
        Summable (fun n : ℕ => u n * t ^ (n + 1)) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (hu n) (pow_nonneg ht.1 _))
        (fun n => mul_le_of_le_one_right (hu n) (pow_le_one₀ ht.1 ht.2)) hs
    simp_rw [sub_mul]
    rw [(hpow w hw hsw).tsum_sub (hpow v hv hsv),
      weight_power_series_eq hw hsw ht.1 ht.2,
      weight_power_series_eq hv hsv ht.1 ht.2]
    ring

private theorem series_low_coeff_bound
    (d : ℕ → ℝ) (N : ℕ) (hs : Summable (fun n => |d n|))
    (hd : ∑' n, |d n| ≤ 4) {ε : ℝ}
    (he : 0 < ε)
    (hdata : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 100),
      |∑' n, d n * t ^ (n + 1)| ≤ ε)
    {n : ℕ} (hn : n < N) :
    |d n| ≤ ε * (5000 : ℝ)^N + (1 / 25 : ℝ) * (1 / 2 : ℝ)^N := by
  let P := truncatedSeries d (2 * N)
  let E := ε + (4 : ℝ) * (1 / 100 : ℝ) ^ (2 * N + 1)
  have hE : 0 < E := by dsimp [E]; positivity
  have hp : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 100), |P.eval t| ≤ E :=
    fun t ht => truncatedSeries_eval_bound d (2 * N) hs hd ht.1 ht.2 (by norm_num) (hdata t ht)
  have hn₂ : n < 2 * N := by omega
  have hc := short_interval_budget P (truncatedSeries_degree d (2 * N))
    (by norm_num : (0 : ℝ) < 1 / 100) hE hp (n + 1)
  change |(truncatedSeries d (2 * N)).coeff (n + 1)| *
    ((1 / 100 : ℝ) / 2) ^ (n + 1) ≤ _ at hc
  rw [truncatedSeries_coeff d hn₂, show (1 / 100 : ℝ) / 2 = 1 / 200 by norm_num] at hc
  have hscl : |d n| * (1 / 200 : ℝ)^N ≤ E * (5 : ℝ)^(2 * N) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (show n + 1 ≤ N by omega)) (abs_nonneg _)).trans hc
  have hb := (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 200) N)).mpr hscl
  refine hb.trans_eq ?_
  dsimp [E]
  rw [pow_mul, pow_succ (1 / 100 : ℝ), pow_mul, add_mul, add_div]
  congr 1
  · rw [mul_div_assoc, ← div_pow]
    norm_num
  · rw [show (4 : ℝ) * (((1 / 100 : ℝ)^2)^N * (1 / 100)) * ((5 : ℝ)^2)^N =
        (4 * (1 / 100 : ℝ)) * (((1 / 100 : ℝ)^2)^N * ((5 : ℝ)^2)^N) by ring,
      mul_div_assoc, ← mul_pow, ← div_pow]
    norm_num


private def recoveryPrefactor : ℝ := 2 * (2 * Real.sqrt (8 * Real.pi) + 4)

private theorem recoveryPrefactor_pos : 0 < recoveryPrefactor := by
  unfold recoveryPrefactor
  positivity

private theorem signed_moment_budget {w v : ℕ → ℝ} {q : ℕ}
    (hw : ∀ n, 0 ≤ w n) (hv : ∀ n, 0 ≤ v n)
    (hqw : Summable (fun n : ℕ => (n + 1 : ℝ)^q * w n))
    (hqv : Summable (fun n : ℕ => (n + 1 : ℝ)^q * v n))
    (hcap : (∑' n : ℕ, (n + 1 : ℝ)^q * w n) + (∑' n : ℕ, (n + 1 : ℝ)^q * v n) ≤ 4) :
    Summable (fun n : ℕ => (n + 1 : ℝ)^q * |w n - v n|) ∧
      (∑' n : ℕ, (n + 1 : ℝ)^q * |w n - v n|) ≤ 4 := by
  have hle (n : ℕ) :
      (n + 1 : ℝ)^q * |w n - v n| ≤ (n + 1 : ℝ)^q * w n + (n + 1 : ℝ)^q * v n := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [abs_of_nonneg (hw n), abs_of_nonneg (hv n)] using abs_sub (w n) (v n))
      (by positivity)
  have hs := Summable.of_nonneg_of_le
    (fun n : ℕ => mul_nonneg (by positivity : 0 ≤ (n + 1 : ℝ)^q) (abs_nonneg (w n - v n)))
    hle (hqw.add hqv)
  refine ⟨hs, (hs.tsum_le_tsum hle (hqw.add hqv)).trans ?_⟩
  simpa only [hqw.tsum_add hqv] using hcap

private theorem discrete_recovery {w v : ℕ → ℝ} {q N : ℕ}
    (hq : 1 ≤ q) (hN : 0 < N)
    (hw : ∀ n, 0 ≤ w n) (hv : ∀ n, 0 ≤ v n)
    (hqw : Summable (fun n : ℕ => (n + 1 : ℝ)^q * w n))
    (hqv : Summable (fun n : ℕ => (n + 1 : ℝ)^q * v n))
    (hcap : (∑' n : ℕ, (n + 1 : ℝ)^q * w n) + (∑' n : ℕ, (n + 1 : ℝ)^q * v n) ≤ 4)
    {δ : ℝ} (hδ : 0 ≤ δ) (hscale : δ ≤ ((1 / 16384 : ℝ)^N)^4)
    (hnoise : ∀ k ∈ Icc (0 : ℝ) 1,
      |multiplicityCoefficient w k - multiplicityCoefficient v k| ≤ δ) :
    (∑' n : ℕ, (n + 1 : ℝ) * |w n - v n|) ≤
      (N : ℝ)^2 * ((recoveryPrefactor + 1 / 25) * (1 / 2 : ℝ)^N) +
        4 / (N + 1 : ℝ)^(q - 1) := by
  have hone (n : ℕ) : 1 ≤ (n + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hpow (n : ℕ) : (n + 1 : ℝ) ≤ (n + 1 : ℝ)^q := by
    simpa only [pow_one] using pow_le_pow_right₀ (hone n) hq
  have hfirst (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
      (hqu : Summable (fun n : ℕ => (n + 1 : ℝ)^q * u n)) :
      Summable (fun n : ℕ => (n + 1 : ℝ) * u n) ∧
        (∑' n : ℕ, (n + 1 : ℝ) * u n) ≤ (∑' n : ℕ, (n + 1 : ℝ)^q * u n) ∧
          Summable u ∧ (∑' n, u n) ≤ (∑' n : ℕ, (n + 1 : ℝ)^q * u n) := by
    have ht (n : ℕ) := mul_le_mul_of_nonneg_right (hpow n) (hu n)
    have hs := Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hu n)) ht hqu
    have h₀ (n : ℕ) : u n ≤ (n + 1 : ℝ) * u n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hone n) (hu n)
    have hsu := Summable.of_nonneg_of_le hu h₀ hs
    have hsle := hs.tsum_le_tsum ht hqu
    exact ⟨hs, hsle, hsu, (hsu.tsum_le_tsum h₀ hs).trans hsle⟩
  obtain ⟨hsw, hsw_le, hsw₀, hwMass⟩ := hfirst w hw hqw
  obtain ⟨hsv, hsv_le, hsv₀, hvMass⟩ := hfirst v hv hqv
  obtain ⟨habs, habs₄, hseries⟩ :=
    signed_power_series_budget hw hv hsw₀ hsv₀ ((add_le_add hwMass hvMass).trans hcap)
  let h := (1 / 16384 : ℝ)^N
  let M := (∑' n : ℕ, (n + 1 : ℝ) * w n) + (∑' n : ℕ, (n + 1 : ℝ) * v n)
  have hh : 0 < h := by dsimp [h]; positivity
  have hh₂ : h ≤ 1 / 2 := by
    dsimp [h]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN).trans (by norm_num)
  have hM : M ≤ 4 := (add_le_add hsw_le hsv_le).trans hcap
  have hM₀ : 0 ≤ M := by
    dsimp [M]
    exact add_nonneg (tsum_nonneg fun n => mul_nonneg (by positivity) (hw n))
      (tsum_nonneg fun n => mul_nonneg (by positivity) (hv n))
  have hdom : 2 * δ * (M * Real.pi) ≤ (8 * Real.pi) * h^4 := by
    calc
      _ ≤ 2 * h^4 * (M * Real.pi) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num))
          (mul_nonneg hM₀ Real.pi_pos.le)
      _ ≤ 2 * h^4 * (4 * Real.pi) := by gcongr
      _ = _ := by ring
  have hsq := Real.sqrt_le_sqrt hdom
  rw [Real.sqrt_mul (by positivity : 0 ≤ 8 * Real.pi),
    show h^4 = (h^2)^2 by ring, Real.sqrt_sq (sq_nonneg h)] at hsq
  have hprofile {z : ℝ} (hz : z ≤ 1) (hhz : h < z) :
      |multiplicityProfile w z - multiplicityProfile v z| ≤ (recoveryPrefactor / 2) * h := by
    have hp := profile_noise_bound hw hv hsw hsv hδ hz hh hhz hnoise
    change _ ≤ 2 * Real.sqrt (2 * δ * (M * Real.pi)) / h + h * M at hp
    refine hp.trans ?_
    calc
      _ ≤ 2 * (Real.sqrt (8 * Real.pi) * h^2) / h + h * 4 :=
        add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hh.le)
          (mul_le_mul_of_nonneg_left hM hh.le)
      _ = _ := by unfold recoveryPrefactor; field_simp
  have hdata : ∀ t ∈ Icc (0 : ℝ) (1 / 100),
      |∑' n, (w n - v n) * t ^ (n + 1)| ≤ recoveryPrefactor * h := by
    intro t ht
    have ht₁ : t ≤ 1 := ht.2.trans (by norm_num)
    rw [hseries t ⟨ht.1, ht₁⟩]
    have hleft := hprofile (z := 1) le_rfl (by linarith)
    have hright := hprofile (z := 1 - t) (by linarith [ht.1]) (by linarith [ht.2])
    exact (abs_sub _ _).trans ((add_le_add hleft hright).trans_eq (by ring))
  have hsmall (n : ℕ) (hn : n < N) : |w n - v n| ≤
      (recoveryPrefactor + 1 / 25) * (1 / 2 : ℝ)^N := by
    have hc := series_low_coeff_bound (fun j => w j - v j) N habs habs₄
      (mul_pos recoveryPrefactor_pos hh) hdata hn
    have hamp : h * (5000 : ℝ)^N ≤ (1 / 2 : ℝ)^N := by
      dsimp [h]
      rw [← mul_pow]
      apply pow_le_pow_left₀ <;> norm_num
    calc
      _ ≤ _ := hc
      _ = recoveryPrefactor * (h * (5000 : ℝ)^N) + (1 / 25 : ℝ) * (1 / 2 : ℝ)^N := by ring
      _ ≤ recoveryPrefactor * (1 / 2 : ℝ)^N + (1 / 25 : ℝ) * (1 / 2 : ℝ)^N :=
        add_le_add_left (mul_le_mul_of_nonneg_left hamp recoveryPrefactor_pos.le) _
      _ = _ := by ring
  obtain ⟨hsum, hsum₄⟩ := signed_moment_budget hw hv hqw hqv hcap
  exact weighted_distance_bound (fun n => w n - v n) hq hsum hsum₄ hsmall

private theorem geometric_tail_eventually (q : ℕ) (hq : 1 ≤ q) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (N : ℝ)^2 * ((recoveryPrefactor + 1 / 25) * (1 / 2 : ℝ)^N) ≤
        1 / (N + 1 : ℝ)^(q - 1) := by
  have hgeom := tendsto_pow_const_mul_const_pow_of_lt_one (q + 1)
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  have hshift := (hgeom.comp (tendsto_add_atTop_nat 1)).const_mul
    (2 * (recoveryPrefactor + 1 / 25))
  have ht : Tendsto (fun N : ℕ => (N + 1 : ℝ)^(q + 1) *
      ((recoveryPrefactor + 1 / 25) * (1 / 2 : ℝ)^N)) atTop (𝓝 0) := by
    simp only [mul_zero] at hshift
    refine hshift.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, pow_succ (1 / 2 : ℝ), Nat.cast_add, Nat.cast_one]
    ring
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ht.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨N₀, fun N hN => ?_⟩
  apply (le_div_iff₀ (by positivity : 0 < (N + 1 : ℝ)^(q - 1))).mpr
  have hgeom₀ : 0 ≤ (recoveryPrefactor + 1 / 25) * (1 / 2 : ℝ)^N :=
    mul_nonneg (by linarith [recoveryPrefactor_pos]) (by positivity)
  calc
    _ ≤ (N + 1 : ℝ)^2 * ((recoveryPrefactor + 1 / 25) * (1 / 2 : ℝ)^N) *
        (N + 1 : ℝ)^(q - 1) := by
      have hsq : (N : ℝ)^2 ≤ (N + 1 : ℝ)^2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg N) (by linarith) 2
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsq hgeom₀) (by positivity)
    _ = _ := by
      rw [mul_right_comm, ← pow_add, show 2 + (q - 1) = q + 1 by omega]
    _ ≤ 1 := hN₀ N hN

/-- Uniform logarithmic stability of multiplicity recovery under a joint moment cap.
Index `n` refers to the positive multiplicity `n + 1`. -/
theorem bounded_moment_coefficient_stability (q : ℕ) (hq : 1 ≤ q) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (w v : ℕ → ℝ), (∀ n, 0 ≤ w n) → (∀ n, 0 ≤ v n) →
        Summable (fun n : ℕ => (n + 1 : ℝ)^q * w n) →
        Summable (fun n : ℕ => (n + 1 : ℝ)^q * v n) →
        (∑' n : ℕ, (n + 1 : ℝ)^q * w n) + (∑' n : ℕ, (n + 1 : ℝ)^q * v n) ≤ 4 →
        ∀ δ : ℝ, 0 < δ → δ < 1 →
          (∀ k ∈ Icc (0 : ℝ) 1,
            |multiplicityCoefficient w k - multiplicityCoefficient v k| ≤ δ) →
          (∑' n : ℕ, (n + 1 : ℝ) * |w n - v n|) ≤
            min 4 (A / (Real.log (1 / δ))^(q - 1)) := by
  obtain ⟨N₀, hN₀⟩ := geometric_tail_eventually q hq
  let c : ℝ := -Real.log ((1 / 16384 : ℝ)^4)
  have hc : 0 < c := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  let cutoff : ℝ := c * (N₀ + 1)
  let A : ℝ := max (5 * c^(q - 1)) (4 * cutoff^(q - 1))
  have hA : 5 * c^(q - 1) ≤ A := le_max_left _ _
  refine ⟨A, (show 0 < 5 * c^(q - 1) by positivity).trans_le hA, ?_⟩
  intro w v hw hv hqw hqv hcap δ hδ hδ₁ hnoise
  let L := Real.log (1 / δ)
  have hL : L = -Real.log δ := by simp [L, one_div, Real.log_inv]
  have hLpos : 0 < L := by rw [hL]; exact neg_pos.mpr (Real.log_neg hδ hδ₁)
  obtain ⟨hs, hbudget⟩ := signed_moment_budget hw hv hqw hqv hcap
  have hdist : (∑' n : ℕ, (n + 1 : ℝ) * |w n - v n|) ≤ 4 := by
    simpa using weighted_distance_bound (N := 0) (fun n => w n - v n) hq hs hbudget
      (B := 0) (fun n hn => (Nat.not_lt_zero n hn).elim)
  refine le_min hdist ?_
  by_cases hLlarge : cutoff ≤ L
  swap
  · refine hdist.trans ((le_div_iff₀ (pow_pos hLpos _)).mpr ?_)
    have hpow := pow_le_pow_left₀ hLpos.le (le_of_not_ge hLlarge) (q - 1)
    exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans (le_max_right _ _)
  let N := ⌊L / c⌋₊
  have hNlarge : N₀ + 1 ≤ N := by
    apply (Nat.le_floor_iff' (by omega)).mpr
    apply (le_div_iff₀ hc).mpr
    push_cast
    dsimp [cutoff] at hLlarge
    linarith
  have hN : 0 < N := by omega
  have hNc : (N : ℝ) * c ≤ L :=
    (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hLpos.le hc.le))
  have hLbound : L < (N + 1 : ℝ) * c :=
    (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (L / c))
  have hscale : δ ≤ ((1 / 16384 : ℝ)^N)^4 := by
    have h := Real.exp_le_exp.mpr (show -L ≤ (N : ℝ) * (-c) by linarith)
    rw [hL, neg_neg, Real.exp_log hδ, Real.exp_nat_mul] at h
    have hc' : Real.exp (-c) = (1 / 16384 : ℝ)^4 := by
      dsimp [c]
      rw [neg_neg, Real.exp_log (by norm_num)]
    rw [hc', ← pow_mul, mul_comm 4, pow_mul] at h
    exact h
  have hsum := discrete_recovery hq hN hw hv hqw hqv hcap hδ.le hscale hnoise
  have htail := hN₀ N (by omega)
  refine le_trans ?_ (div_le_div_of_nonneg_right hA (pow_nonneg hLpos.le _))
  refine hsum.trans ((add_le_add_left htail _).trans ?_)
  rw [← add_div, show (1 : ℝ) + 4 = 5 by norm_num]
  have hcompare : L^(q - 1) ≤ ((N + 1 : ℝ) * c)^(q - 1) :=
    pow_le_pow_left₀ hLpos.le hLbound.le (q - 1)
  rw [mul_pow] at hcompare
  change (5 : ℝ) / (N + 1 : ℝ)^(q - 1) ≤ (5 * c^(q - 1)) / L^(q - 1)
  apply (div_le_div_iff₀ (by positivity) (pow_pos hLpos _)).mpr
  exact (mul_le_mul_of_nonneg_left hcompare (by norm_num : (0 : ℝ) ≤ 5)).trans_eq (by ring)

end D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentStability
