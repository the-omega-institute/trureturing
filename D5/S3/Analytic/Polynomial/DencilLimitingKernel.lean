/- GID: D5/S3/Analytic/Polynomial/DencilLimitingKernel
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilLimitingKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two-term secant bound for Dencil's limiting correlation kernel. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dencil's limiting correlation kernel

The rational kernel in [equation (20.4)](https://arxiv.org/html/2612.04540v1#S20.E4)
has a secant lower bound that retains the first two terms of its expansion at
the left endpoint.
-/

open Set MeasureTheory intervalIntegral

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

@[expose] public noncomputable section

/-- The Chebyshev kernel in the limiting integral as a function of (x=-cos u). -/
def limitingKernel (s x : ℝ) : ℝ :=
  (1 - s ^ 2) / (1 - 2 * s * x + s ^ 2) ^ 2

private theorem limitingKernel_secant_lower_with_quadratic {s x q : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hx : -1 < x) (hx₁ : x < 1) (hq : q ≤ 1) :
    (4 * s * (1 - s ^ 2) / (1 + s) ^ 6) * (1 + 3 * s * (x + 1) / (1 + s) ^ 2 + 8 * q * (s * (x + 1) / (1 + s) ^ 2) ^ 2) ≤
      (limitingKernel s x - limitingKernel s (-1)) / (x + 1) := by
  have hξ : 0 < x + 1 := by linarith
  have hbase : 0 < 1 + s := by linarith
  have hden : 0 < 1 - 2 * s * x + s ^ 2 := by
    rw [show 1 - 2 * s * x + s ^ 2 = (1 - s) ^ 2 + 2 * s * (1 - x) by ring]
    rcases hs.eq_or_lt with rfl | hs
    · norm_num
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (by linarith))
  set D := (1 + s) ^ 2
  set b := 2 * s * (x + 1) / D with hb
  have hD : 0 < D := by positivity
  have hb₀ : 0 ≤ b := by positivity
  have hb₁ : b < 1 := (div_lt_one hD).mpr (by dsimp [D]; nlinarith only [hden])
  have hbpos : 0 < 1 - b := by linarith
  have hfrac : 2 + 3 * b + 4 * q * b ^ 2 ≤ (2 - b) / (1 - b) ^ 2 := by
    apply (le_div_iff₀ (pow_pos hbpos 2)).mpr
    have hrem : 0 ≤ b ^ 3 * (5 - 4 * b) := mul_nonneg (pow_nonneg hb₀ _) (by linarith)
    have hquad := mul_le_mul_of_nonneg_right hq (show 0 ≤ 4 * b ^ 2 * (1 - b) ^ 2 by positivity)
    nlinarith only [hrem, hquad]
  have hweight : 0 ≤ (1 - s ^ 2) * (2 * s) / D ^ 3 := by
    have : 0 ≤ 1 - s ^ 2 := by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hs₁), hs₁]
    positivity
  have hleft :
      (1 - s ^ 2) * (2 * s) / D ^ 3 * (2 + 3 * b + 4 * q * b ^ 2) =
        (4 * s * (1 - s ^ 2) / (1 + s) ^ 6) * (1 + 3 * s * (x + 1) / (1 + s) ^ 2 + 8 * q * (s * (x + 1) / (1 + s) ^ 2) ^ 2) := by
    dsimp [D, b]
    ring
  have hright :
      (1 - s ^ 2) * (2 * s) / D ^ 3 * ((2 - b) / (1 - b) ^ 2) =
        (limitingKernel s x - limitingKernel s (-1)) / (x + 1) := by
    have hden' : D - 2 * s * (x + 1) = 1 - 2 * s * x + s ^ 2 := by
      dsimp [D]
      ring
    have hfactor : 1 - b = (1 - 2 * s * x + s ^ 2) / D := by
      rw [hb, ← hden', sub_div, div_self hD.ne']
    rw [hfactor, hb, limitingKernel, limitingKernel,
      show 1 - 2 * s * (-1) + s ^ 2 = D by dsimp [D]; ring]
    rw [← hden']
    set E := D - 2 * s * (x + 1) with hE
    have hne : E ≠ 0 := hden' ▸ hden.ne'
    field_simp [hne]
    rw [hE]
    ring
  rw [← hleft, ← hright]
  exact mul_le_mul_of_nonneg_left hfrac hweight

/-- The kernel secant dominates its left-end derivative times the first-order
correction (1+3s(x+1)/(1+s)^2). -/
theorem limitingKernel_secant_lower {s x : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hx : -1 < x) (hx₁ : x < 1) :
    (4 * s * (1 - s ^ 2) / (1 + s) ^ 6) * (1 + 3 * s * (x + 1) / (1 + s) ^ 2) ≤
      (limitingKernel s x - limitingKernel s (-1)) / (x + 1) := by
  simpa using limitingKernel_secant_lower_with_quadratic hs hs₁ hx hx₁ (q := 0) (by norm_num)

/-- The sum of the lag-weighted Chebyshev kernel for an interior angle.
The geometric parameter may be zero and stays strictly below one. -/
theorem hasSum_limitingKernel {s θ : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1)
    (hθ : Real.sin θ ≠ 0) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * s ^ k *
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ))
      (limitingKernel s (Real.cos θ)) := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  let q := (s : ℂ) * z
  have hq : ‖q‖ < 1 := by
    simpa [q, z, norm_mul, Real.norm_of_nonneg hs, Complex.norm_exp_ofReal_mul_I] using hs₁
  have hsum : HasSum (fun k : ℕ => ((k : ℂ) + 1) * q ^ k) (1 / (1 - q) ^ 2) := by
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] using
      hasSum_choose_mul_geometric_of_norm_lt_one 1 hq
  have him := Complex.hasSum_im (hsum.mul_left z)
  have hcoeff (k : ℕ) :
      (z * (((k : ℂ) + 1) * q ^ k)).im =
        Real.sin θ * (((k : ℝ) + 1) * s ^ k *
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ)) := by
    have hU : (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ =
        Real.sin (((k : ℝ) + 1) * θ) := by exact_mod_cast (Polynomial.Chebyshev.U_real_cos (n := (k : ℤ)) (θ := θ))
    rw [show z * (((k : ℂ) + 1) * q ^ k) =
        (↑(((k : ℝ) + 1) * s ^ k) : ℂ) * z ^ (k + 1) by
          dsimp only [q]
          rw [mul_pow, pow_succ]
          push_cast
          ring,
      Complex.im_ofReal_mul, show z = Complex.exp ((θ : ℂ) * Complex.I) from rfl,
      ← Complex.exp_nat_mul,
      show ((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        (↑(((k : ℝ) + 1) * θ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, ← hU]
    ring
  have hzRe : z.re = Real.cos θ := Complex.exp_ofReal_mul_I_re _
  have hzIm : z.im = Real.sin θ := Complex.exp_ofReal_mul_I_im _
  have hnorm : Complex.normSq (1 - q) = 1 - 2 * s * Real.cos θ + s ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [q, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, hzRe, hzIm]
    linear_combination s ^ 2 * (Real.sin_sq_add_cos_sq θ)
  have himVal : (z * (1 / (1 - q) ^ 2)).im = Real.sin θ * limitingKernel s (Real.cos θ) := by
    rw [mul_one_div, Complex.div_im, pow_two, Complex.normSq_mul, hnorm, ← sub_div]
    unfold limitingKernel
    rw [← mul_div_assoc, pow_two (1 - 2 * s * Real.cos θ + s ^ 2)]
    congr 1
    simp only [q, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, hzRe, hzIm]
    linear_combination -(Real.sin θ * s ^ 2) * (Real.sin_sq_add_cos_sq θ)
  rw [himVal] at him
  simp_rw [hcoeff] at him
  simpa only [inv_mul_cancel_left₀ hθ] using him.mul_left (Real.sin θ)⁻¹

/-- The weight in (20.4) after taking (s^{-t}) out of the ratio power. -/
def limitingBetaWeight (t s : ℝ) : ℝ :=
  s ^ (-t) * (1 - s) ^ (1 + t) * ((1 - (1 - s) ^ (1 + t)) / s)

/-- The integral on the right-hand side of (20.4) with (x=-cos u). -/
def limitingCorrelationIntegral (t x : ℝ) : ℝ :=
  (Real.sin (Real.pi * t) / (Real.pi * t * (1 + t) ^ 2)) *
    ∫ s : ℝ in 0..1, limitingBetaWeight t s * limitingKernel s x

private theorem limitingBetaWeight_nonneg {t s : ℝ} (ht : 0 < t)
    (hs : s ∈ Ioo (0 : ℝ) 1) : 0 ≤ limitingBetaWeight t s := by
  have h₁s : 0 ≤ 1 - s := by linarith [hs.2]
  have hle : (1 - s) ^ (1 + t) ≤ 1 :=
    Real.rpow_le_one h₁s (by linarith [hs.1]) (by positivity)
  unfold limitingBetaWeight
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg h₁s _))
    (div_nonneg (sub_nonneg.mpr hle) hs.1.le)

theorem limitingBetaWeight_intervalIntegrable {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    IntervalIntegrable (limitingBetaWeight t) volume 0 1 := by
  have hp : IntervalIntegrable (fun s : ℝ => (1 + t) * s ^ (-t)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -t)).const_mul _
  refine hp.mono_fun' (by unfold limitingBetaWeight; fun_prop) ?_
  have ha : ∀ᵐ s : ℝ ∂(volume.restrict (uIoc (0 : ℝ) 1)), s ∈ Ioo (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ha] with s hs
  rw [Real.norm_of_nonneg (limitingBetaWeight_nonneg ht hs)]
  have h₁s : 0 ≤ 1 - s := by linarith [hs.2]
  have hp₁ : (1 - s) ^ (1 + t) ≤ 1 :=
    Real.rpow_le_one h₁s (by linarith [hs.1]) (by positivity)
  have hbern := one_add_mul_self_le_rpow_one_add (s := -s) (p := 1 + t)
    (by linarith [hs.2]) (by linarith)
  rw [← sub_eq_add_neg] at hbern
  have hW : (1 - (1 - s) ^ (1 + t)) / s ≤ 1 + t :=
    (div_le_iff₀ hs.1).mpr (by linarith)
  calc
    limitingBetaWeight t s ≤ s ^ (-t) * 1 * (1 + t) := by
      unfold limitingBetaWeight
      have hsPow := Real.rpow_nonneg hs.1.le (-t)
      have hW₀ := div_nonneg (sub_nonneg.mpr hp₁) hs.1.le
      gcongr
    _ = (1 + t) * s ^ (-t) := by ring

private theorem limitingKernel_continuousOn {x : ℝ} (hx₁ : x < 1) :
    ContinuousOn (fun s : ℝ => limitingKernel s x) (Icc 0 1) := by
  unfold limitingKernel
  refine (by fun_prop : ContinuousOn (fun s : ℝ => 1 - s ^ 2) _).div (by fun_prop) ?_
  intro s hs
  apply pow_ne_zero
  rw [show 1 - 2 * s * x + s ^ 2 = (1 - s) ^ 2 + 2 * s * (1 - x) by ring]
  rcases hs.1.eq_or_lt with rfl | hpos
  · norm_num
  · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (by linarith))).ne'

private theorem limitingCorrelationIntegral_secant_lower_with_quadratic {t x q : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hx : -1 < x) (hx₁ : x < 1) (hq : q ≤ 1) :
    (Real.sin (Real.pi * t) / (Real.pi * t * (1 + t) ^ 2)) *
      (∫ s : ℝ in 0..1, limitingBetaWeight t s *
        ((4 * s * (1 - s ^ 2) / (1 + s) ^ 6) * (1 + 3 * s * (x + 1) / (1 + s) ^ 2 + 8 * q * (s * (x + 1) / (1 + s) ^ 2) ^ 2))) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) := by
  have hw := limitingBetaWeight_intervalIntegrable ht ht₁
  have hKx : ContinuousOn (fun s : ℝ => limitingKernel s x) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact limitingKernel_continuousOn hx₁
  have hK₀ : ContinuousOn (fun s : ℝ => limitingKernel s (-1)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact limitingKernel_continuousOn (by norm_num)
  have hKxI := hw.mul_continuousOn hKx
  have hK₀I := hw.mul_continuousOn hK₀
  have hL : ContinuousOn (fun s : ℝ =>
      (4 * s * (1 - s ^ 2) / (1 + s) ^ 6) * (1 + 3 * s * (x + 1) / (1 + s) ^ 2 + 8 * q * (s * (x + 1) / (1 + s) ^ 2) ^ 2)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hden (m : ℕ) : ∀ s ∈ Icc (0 : ℝ) 1, (1 + s) ^ m ≠ 0 := by
      intro s hs
      exact pow_ne_zero m (by linarith [hs.1])
    have hf : ContinuousOn (fun s : ℝ => s * (x + 1) / (1 + s) ^ 2) (Icc 0 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) (hden 2)
    have hlin : ContinuousOn (fun s : ℝ => 3 * s * (x + 1) / (1 + s) ^ 2) (Icc 0 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) (hden 2)
    exact (ContinuousOn.div (by fun_prop) (by fun_prop) (hden 6)).mul
      ((continuousOn_const.add hlin).add ((hf.pow 2).const_mul (8 * q)))
  have hR := hw.mul_continuousOn ((hKx.sub hK₀).div_const (x + 1))
  unfold limitingCorrelationIntegral
  rw [← mul_sub, mul_div_assoc, ← integral_sub hKxI hK₀I, ← intervalIntegral.integral_div]
  apply mul_le_mul_of_nonneg_left _ (by
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht)
      (by nlinarith [Real.pi_pos])
    positivity)
  refine integral_mono_on_of_le_Ioo zero_le_one (hw.mul_continuousOn hL) ?_ ?_
  · exact hR.congr (fun s _ => by simp only [Pi.sub_apply]; ring)
  · intro s hs
    calc
      _ ≤ limitingBetaWeight t s * ((limitingKernel s x - limitingKernel s (-1)) / (x + 1)) :=
        mul_le_mul_of_nonneg_left (limitingKernel_secant_lower_with_quadratic hs.1.le hs.2.le hx hx₁ hq)
          (limitingBetaWeight_nonneg ht hs)
      _ = _ := by ring

/-- Integrating the pointwise secant against the positive weight from (20.4)
preserves the two-term lower bound for all (-1<x<1). -/
theorem limitingCorrelationIntegral_secant_lower {t x : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hx : -1 < x) (hx₁ : x < 1) :
    (Real.sin (Real.pi * t) / (Real.pi * t * (1 + t) ^ 2)) *
      (∫ s : ℝ in 0..1, limitingBetaWeight t s *
        ((4 * s * (1 - s ^ 2) / (1 + s) ^ 6) * (1 + 3 * s * (x + 1) / (1 + s) ^ 2))) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) := by
  simpa using limitingCorrelationIntegral_secant_lower_with_quadratic ht ht₁ hx hx₁
    (q := 0) (by norm_num)

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
