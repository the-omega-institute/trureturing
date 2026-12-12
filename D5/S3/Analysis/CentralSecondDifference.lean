/- GID: D5/S3/Analysis/CentralSecondDifference
   generality: G
   mirror-B: D5/B/S3/Analysis/CentralSecondDifference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Analytic/Interpolation/ConcaveKernelDividedDifference]
   utility: none
   digest: Normalized inverse-power differences give a positive Hankel form through a tent integral. -/

import Mathlib.Analysis.Calculus.Deriv.ZPow
import D5.S3.Analytic.Interpolation.ConcaveKernelDividedDifference
import Mathlib.Tactic.Ring

/-! A square-integral identity for the Hankel form of central inverse-power differences. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open D5.S3.Analytic.Interpolation.ConcaveKernelDividedDifference
open scoped Interval BigOperators

namespace D5.S3.Analysis.CentralSecondDifference

private theorem eq_integral_tent (f f' f'' : ℝ → ℝ) (x h : ℝ) (hh : 0 ≤ h)
    (hf : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt f' (f'' t) t)
    (hf'' : ContinuousOn f'' (Icc (x - h) (x + h))) :
    f (x - h) - 2 * f x + f (x + h) =
      ∫ t in x - h..x + h, (h - |t - x|) * f'' t := by
  rcases hh.eq_or_lt with rfl | hh
  · simp
    ring
  have hleft : x - h < x := sub_lt_self _ hh
  have hright : x < x + h := lt_add_of_pos_right _ hh
  have he := intervalIntegral_tent_eq_slope_sub_slope hleft hright hf hf' hf''
  rw [show x - (x - h) = h by ring, show x + h - x = h by ring] at he
  have hscale : (∫ t in x - h..x + h, (h - |t - x|) * f'' t) =
      h * ∫ t in x - h..x + h,
        f'' t * min ((t - (x - h)) / h) ((x + h - t) / h) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rcases le_total t x with htx | hxt
    · rw [abs_of_nonpos (sub_nonpos.mpr htx), min_eq_left]
      · field_simp
        ring
      · exact (div_le_div_iff_of_pos_right hh).mpr (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr hxt), min_eq_right]
      · field_simp
        ring
      · exact (div_le_div_iff_of_pos_right hh).mpr (by linarith)
  rw [hscale, he]
  field_simp
  ring

/-- The tent representation of the central second difference of a nonnegative inverse power. -/
private theorem inverse_pow (n : ℕ) (x h : ℝ) (hh : 0 ≤ h) (hx : h < x) :
    (x - h) ^ (-(n : ℤ)) - 2 * x ^ (-(n : ℤ)) + (x + h) ^ (-(n : ℤ)) =
      (n : ℝ) * (n + 1) * ∫ t in x - h..x + h,
        (h - |t - x|) * t ^ (-(n : ℤ) - 2) := by
  have hpos (t : ℝ) (ht : t ∈ Icc (x - h) (x + h)) : 0 < t :=
    (sub_pos.mpr hx).trans_le ht.1
  let p : ℤ := -(n : ℤ)
  have hf (t : ℝ) (ht : t ∈ Icc (x - h) (x + h)) :
      HasDerivAt (fun y : ℝ => y ^ p) ((p : ℝ) * t ^ (p - 1)) t :=
    hasDerivAt_zpow p t (Or.inl (hpos t ht).ne')
  have hf' (t : ℝ) (ht : t ∈ Icc (x - h) (x + h)) :
      HasDerivAt (fun y : ℝ => (p : ℝ) * y ^ (p - 1))
        ((p : ℝ) * (p - 1 : ℤ) * t ^ (p - 2)) t := by
    have hp : p - 1 - 1 = p - 2 := by ring
    simpa only [hp, mul_assoc] using
      (hasDerivAt_zpow (p - 1) t (Or.inl (hpos t ht).ne')).const_mul (p : ℝ)
  have hcont : ContinuousOn (fun t : ℝ => (p : ℝ) * (p - 1 : ℤ) * t ^ (p - 2))
      (Icc (x - h) (x + h)) :=
    fun t ht =>
      (NormedField.continuousAt_zpow.mpr (Or.inl (hpos t ht).ne')).continuousWithinAt.const_mul _
  have hcoef : (p : ℝ) * (p - 1 : ℤ) = (n : ℝ) * (n + 1) := by
    simp only [p, Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    ring
  rw [eq_integral_tent _ _ _ x h hh hf hf' hcont]
  simp_rw [hcoef, mul_left_comm (h - |_|)]
  rw [intervalIntegral.integral_const_mul]

/-- The normalized central difference at inverse-power index k+1. -/
noncomputable def moment (x h : ℝ) (k : ℕ) : ℝ :=
  let n := k + 1
  ((x - h) ^ (-(n : ℤ)) - 2 * x ^ (-(n : ℤ)) + (x + h) ^ (-(n : ℤ))) /
    ((n : ℝ) * (n + 1))

private theorem moment_eq (x h : ℝ) (k : ℕ) (hh : 0 ≤ h) (hx : h < x) :
    moment x h k = ∫ t in x - h..x + h, (h - |t - x|) * (t⁻¹)^3 * (t⁻¹)^k := by
  have hd : ((k + 1 : ℕ) : ℝ) * (↑(k + 1 : ℕ) + 1) ≠ 0 := by positivity
  unfold moment
  dsimp only
  rw [inverse_pow (k + 1) x h hh hx, mul_div_cancel_left₀ _ hd]
  apply intervalIntegral.integral_congr
  intro t _
  have hp : (t⁻¹)^3 * (t⁻¹)^k = t ^ (-((k + 1 : ℕ) : ℤ) - 2) := by
    rw [← pow_add, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    push_cast
    ring
  dsimp only
  rw [mul_assoc, hp]

/-- The normalized inverse-power Hankel form is the integral of a square
against a nonnegative reciprocal tent weight. -/
theorem hankel_integral (x h : ℝ) (hh : 0 ≤ h) (hx : h < x)
    {ι : Type*} (I : Finset ι) (k : ι → ℕ) (c : ι → ℝ) :
    let readout := ∫ t in x - h..x + h,
      (h - |t - x|) * (t⁻¹)^3 * (∑ i ∈ I, c i * (t⁻¹)^(k i))^2
    (∑ i ∈ I, ∑ j ∈ I, c i * c j * moment x h (k i + k j)) = readout ∧ 0 ≤ readout := by
  dsimp only
  let K (t : ℝ) := (h - |t - x|) * (t⁻¹)^3
  let F (i j : ι) (t : ℝ) := c i * c j * (K t * (t⁻¹)^(k i + k j))
  have hab : x - h ≤ x + h := by linarith
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (Icc (x - h) (x + h)) := by
    intro t ht
    exact (continuousAt_inv₀ ((sub_pos.mpr hx).trans_le ht.1).ne').continuousWithinAt
  have hK : ContinuousOn K (Icc (x - h) (x + h)) := by
    have hw : Continuous (fun t : ℝ => h - |t - x|) :=
      continuous_const.sub (continuous_id.sub continuous_const).abs
    exact hw.continuousOn.mul (hcont.pow 3)
  have hint (i j : ι) : IntervalIntegrable (F i j) volume (x - h) (x + h) := by
    exact (continuousOn_const.mul (hK.mul (hcont.pow (k i + k j)))).intervalIntegrable_of_Icc hab
  have hrow (i : ι) : IntervalIntegrable (fun t => ∑ j ∈ I, F i j t) volume (x - h) (x + h) := by
    have heq : (fun t => ∑ j ∈ I, F i j t) = ∑ j ∈ I, F i j := by
      funext t
      rw [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum I fun j _ => hint i j
  have hentry (i j : ι) :
      c i * c j * moment x h (k i + k j) = ∫ t in x - h..x + h, F i j t := by
    rw [moment_eq x h _ hh hx, ← intervalIntegral.integral_const_mul]
  refine ⟨?_, ?_⟩
  · simp_rw [hentry, ← intervalIntegral.integral_finsetSum (fun j _ => hint _ j)]
    rw [← intervalIntegral.integral_finsetSum (fun i _ => hrow i)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [F, K]
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  · apply intervalIntegral.integral_nonneg hab
    intro t ht
    have hp : 0 < t := (sub_pos.mpr hx).trans_le ht.1
    have ht' : |t - x| ≤ h := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') (pow_nonneg (inv_nonneg.mpr hp.le) 3))
      (sq_nonneg _)

end D5.S3.Analysis.CentralSecondDifference
