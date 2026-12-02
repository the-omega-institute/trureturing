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

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentStability

open MeasureTheory Set Polynomial Polynomial.Chebyshev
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
    simpa only [show depth 0 = 0 by norm_num [depth], show depth 1 = 1 by norm_num [depth]]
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
      rw [abs_div, abs_neg, abs_of_pos hτ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]] at h
  exact (inv_mul_le_iff₀ hε).mp h

end D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentStability
