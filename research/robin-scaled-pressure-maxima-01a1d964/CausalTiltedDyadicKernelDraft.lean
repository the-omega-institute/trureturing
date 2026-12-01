import D5.S3.Fourier.DyadicConvolutionDensity
import D5.S3.Fourier.DyadicComplexDecay
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Translating the dyadic convolution to the positive axis and tilting it
once gives a compact probability kernel with no Laplace zeros on the
closed right half-plane. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Complex
open D5.S3.Fourier.DyadicConvolutionDensity
open D5.S3.Fourier.InfiniteSincProduct

namespace D5.S3.Fourier.CausalTiltedDyadicKernelDraft

private def rawKernel (L b u : ℝ) : ℝ :=
  dyadicConvolutionDensity L (u - L / 2) * Real.exp (-b * u)

private def mass (L b : ℝ) : ℝ := ∫ u : ℝ, rawKernel L b u

/-- The normalized compact, causal kernel. -/
def kernel (L b u : ℝ) : ℝ := (mass L b)⁻¹ * rawKernel L b u

/-- The direct Laplace multiplier of the real probability kernel. -/
def transform (K : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ, (K u : ℂ) * Complex.exp (-s * u)

private theorem rawKernel_zero {L b u : ℝ} (hL : 0 < L)
    (hu : u ∉ Icc 0 L) : rawKernel L b u = 0 := by
  have hd : dyadicConvolutionDensity L (u - L / 2) = 0 := by
    by_contra hn
    have h := dyadicConvolutionDensity_tsupport L hL
      (subset_closure (show u - L / 2 ∈ Function.support (dyadicConvolutionDensity L) from hn))
    apply hu
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [rawKernel, hd]

private theorem rawKernel_integrable {L b : ℝ} (hL : 0 < L) (hb : 0 < b) :
    Integrable (rawKernel L b) := by
  have hi : Integrable (fun u : ℝ => dyadicConvolutionDensity L (u - L / 2)) :=
    (dyadicConvolutionDensity_integrable L hL).comp_sub_right _
  refine hi.mono' (hi.aestronglyMeasurable.mul (by fun_prop)) ?_
  filter_upwards [] with u
  by_cases hu : u ∈ Icc 0 L
  · have hnonneg := dyadicConvolutionDensity_nonneg L hL (u - L / 2)
    rw [Real.norm_eq_abs, rawKernel, abs_of_nonneg (mul_nonneg hnonneg (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right hnonneg (Real.exp_le_one_iff.mpr (by
      simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hb.le hu.1)))
  · rw [rawKernel_zero hL hu, norm_zero]
    exact dyadicConvolutionDensity_nonneg L hL _

private theorem raw_transform (L b : ℝ) (s : ℂ) :
    transform (rawKernel L b) s =
      Complex.exp (-(s + b) * (L / 2 : ℝ)) *
        densityFourierLaplace (dyadicConvolutionDensity L) (Complex.I * (s + b)) := by
  let f : ℝ → ℂ := fun u => (rawKernel L b u : ℂ) * Complex.exp (-s * u)
  change (∫ u, f u) = _
  rw [← integral_add_right_eq_self f (L / 2)]
  unfold densityFourierLaplace
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  have harg : -((b : ℂ) * ((u : ℂ) + (L / 2 : ℝ))) +
      -s * ((u : ℂ) + (L / 2 : ℝ)) =
      -(s + b) * (L / 2 : ℝ) + (Complex.I * (Complex.I * (s + b))) * u := by
    rw [← mul_assoc Complex.I, Complex.I_mul_I]
    ring
  simp only [f, rawKernel, add_sub_cancel_right, ofReal_mul, ofReal_exp, ofReal_neg,
    ofReal_add]
  rw [mul_assoc, ← Complex.exp_add]
  simp only [neg_mul] at harg ⊢
  rw [harg, Complex.exp_add]
  ring

private theorem density_nonzero {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z.im ≠ 0) :
    densityFourierLaplace (dyadicConvolutionDensity L) z ≠ 0 := by
  rw [dyadicConvolutionDensity_fourierLaplace L hL]
  exact (dyadic_uniform_convolution_product_ne_zero_off_real L hL).2.2.2 z hz

private theorem mass_pos {L b : ℝ} (hL : 0 < L) (hb : 0 < b) : 0 < mass L b := by
  have h := raw_transform L b 0
  simp only [transform, neg_zero, zero_mul, Complex.exp_zero, mul_one, integral_complex_ofReal,
    zero_add] at h
  change (mass L b : ℂ) = _ at h
  have hn : (mass L b : ℂ) ≠ 0 := by
    rw [h]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (density_nonzero hL (by simpa [Complex.mul_im] using hb.ne'))
  have hreal : mass L b ≠ 0 := by exact_mod_cast hn
  exact lt_of_le_of_ne (integral_nonneg (fun u => mul_nonneg
    (dyadicConvolutionDensity_nonneg L hL _) (Real.exp_nonneg _))) hreal.symm

/-- The kernel has mass one, vanishes outside the causal interval, and
does not cancel a pole anywhere in the closed right half-plane. -/
theorem kernel_properties {L b : ℝ} (hL : 0 < L) (hb : 0 < b) :
    Integrable (kernel L b) ∧ (∀ u, 0 ≤ kernel L b u) ∧
    (∀ u ∉ Icc 0 L, kernel L b u = 0) ∧ (∫ u : ℝ, kernel L b u) = 1 ∧
    ∀ s : ℂ, 0 ≤ s.re → transform (kernel L b) s ≠ 0 := by
  have hm : 0 < mass L b := mass_pos hL hb
  refine ⟨(rawKernel_integrable hL hb).const_mul _, ?_, ?_, ?_, ?_⟩
  · exact fun u => mul_nonneg (inv_nonneg.mpr hm.le) (mul_nonneg
      (dyadicConvolutionDensity_nonneg L hL _) (Real.exp_nonneg _))
  · intro u hu
    simp [kernel, rawKernel_zero hL hu]
  · simp only [kernel, integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  · intro s hs
    have hshift : (Complex.I * (s + b)).im ≠ 0 := by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_add, Complex.add_re, Complex.ofReal_re]
      exact (add_pos_of_nonneg_of_pos hs hb).ne'
    simp only [transform, kernel, ofReal_mul, ofReal_inv, mul_assoc, integral_const_mul]
    change (mass L b : ℂ)⁻¹ * transform (rawKernel L b) s ≠ 0
    rw [raw_transform]
    exact mul_ne_zero (inv_ne_zero (by exact_mod_cast hm.ne'))
      (mul_ne_zero (Complex.exp_ne_zero _) (density_nonzero hL hshift))

end D5.S3.Fourier.CausalTiltedDyadicKernelDraft
