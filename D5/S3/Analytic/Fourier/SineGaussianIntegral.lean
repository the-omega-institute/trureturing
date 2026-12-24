/- GID: D5/S3/Analytic/Fourier/SineGaussianIntegral
   generality: I
   mirror-B: D5/B/S3/Analytic/Fourier/SineGaussianIntegral
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The angular sine Gaussian integral is bounded by its interval length divided by the square root of one plus the parameter, with equality only at zero. -/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import D5.S3.FluidDynamics.Fourier.PeriodicAllenCahnDecay

open MeasureTheory Set

namespace D5.S3.Analytic.Fourier.SineGaussianIntegral

noncomputable section

private abbrev weight (b v : ℝ) : ℝ := Real.exp (-b * Real.sin v ^ 2)

/-- The sine Gaussian integrated over the angular interval of length π. -/
def angularIntegral (b : ℝ) : ℝ :=
  ∫ v in -(Real.pi / 2)..(Real.pi / 2), weight b v

private abbrev secondMoment (b : ℝ) : ℝ :=
  ∫ v in -(Real.pi / 2)..(Real.pi / 2), Real.sin v ^ 2 * weight b v

private abbrev fourthMoment (b : ℝ) : ℝ :=
  ∫ v in -(Real.pi / 2)..(Real.pi / 2), Real.sin v ^ 4 * weight b v

private theorem angularIntegral_zero : angularIntegral 0 = Real.pi := by
  simp [angularIntegral, weight]

private theorem angularIntegral_deriv (b : ℝ) :
    HasDerivAt angularIntegral (-secondMoment b) b := by
  have h := D5.S3.FluidDynamics.Fourier.PeriodicAllenCahnDecay.deriv_integral_compact
    (F := weight) (H := fun x v ↦ -(Real.sin v ^ 2) * weight x v)
    (a := -(Real.pi / 2)) (b := Real.pi / 2) (t := b) (δ := 1)
    (by linarith [Real.pi_pos]) zero_lt_one
    (by unfold Function.uncurry weight; fun_prop)
    (by unfold Function.uncurry weight; fun_prop)
    (fun x _ v _ ↦ by
      simpa only [weight, smul_eq_mul, ← Real.exp_eq_exp_ℝ, mul_neg, neg_mul] using
        hasDerivAt_exp_smul_const' (-(Real.sin v ^ 2)) x)
  change HasDerivAt angularIntegral _ b at h
  simpa only [secondMoment, neg_mul, intervalIntegral.integral_neg] using h

private theorem moment_identity (b : ℝ) :
    angularIntegral b - (2 * (1 + b)) * secondMoment b + (2 * b) * fourthMoment b = 0 := by
  have hDerivative (v : ℝ) :
      HasDerivAt (fun t ↦ Real.sin t * Real.cos t * weight b t)
        (weight b v - (2 * (1 + b)) * (Real.sin v ^ 2 * weight b v) +
          (2 * b) * (Real.sin v ^ 4 * weight b v)) v := by
    have h := ((Real.hasDerivAt_sin v).mul (Real.hasDerivAt_cos v)).mul
      (((Real.hasDerivAt_sin v).pow 2).const_mul (-b)).exp
    convert h using 1
    change _ = (Real.cos v * Real.cos v + Real.sin v * -Real.sin v) * weight b v +
      (Real.sin v * Real.cos v) * (weight b v * (-b * (2 * Real.sin v ^ 1 * Real.cos v)))
    linear_combination -(1 - 2 * b * Real.sin v ^ 2) * weight b v * (Real.sin_sq_add_cos_sq v)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ ↦ hDerivative v)
    ((by fun_prop : Continuous (fun v ↦ weight b v -
      (2 * (1 + b)) * (Real.sin v ^ 2 * weight b v) +
      (2 * b) * (Real.sin v ^ 4 * weight b v))).intervalIntegrable
      (μ := volume) (-(Real.pi / 2)) (Real.pi / 2))
  rw [Real.cos_neg, Real.cos_pi_div_two] at hi
  simpa [angularIntegral, secondMoment, fourthMoment, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    Continuous.intervalIntegrable (by fun_prop : Continuous (weight b)) _ _,
    Continuous.intervalIntegrable
      (by fun_prop : Continuous (fun v ↦ (2 * (1 + b)) * (Real.sin v ^ 2 * weight b v))) _ _,
    Continuous.intervalIntegrable
      (by fun_prop : Continuous (fun v ↦ (2 * b) * (Real.sin v ^ 4 * weight b v))) _ _,
    Continuous.intervalIntegrable (by fun_prop : Continuous (fun v ↦ weight b v -
      (2 * (1 + b)) * (Real.sin v ^ 2 * weight b v))) _ _] using hi

private theorem fourthMoment_pos (b : ℝ) : 0 < fourthMoment b := by
  apply intervalIntegral.integral_pos (by linarith [Real.pi_pos])
  · fun_prop
  · intro v _
    positivity
  · refine ⟨Real.pi / 6, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_six]
    positivity

private theorem normalized_deriv (b : ℝ) (hb : 0 ≤ b) :
    HasDerivAt (fun x ↦ Real.sqrt (1 + x) * angularIntegral x)
      (-b * fourthMoment b / Real.sqrt (1 + b)) b := by
  have hs : 0 < Real.sqrt (1 + b) := Real.sqrt_pos.2 (by linarith)
  have hSqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x))
      (1 / (2 * Real.sqrt (1 + b))) b := by
    simpa [Function.comp_def, add_comm] using! (Real.hasDerivAt_sqrt (x := 1 + b) (by linarith)).comp b
      ((hasDerivAt_id b).const_add 1)
  convert hSqrt.mul (angularIntegral_deriv b) using 1
  change -b * fourthMoment b / Real.sqrt (1 + b) =
    (1 / (2 * Real.sqrt (1 + b))) * angularIntegral b +
      Real.sqrt (1 + b) * -secondMoment b
  field_simp [hs.ne']
  rw [Real.sq_sqrt (show 0 ≤ 1 + b by linarith)]
  linarith only [moment_identity b]

/-- On the nonnegative half-line, the sharp bound is attained exactly at zero. -/
theorem angularIntegral_le (b : ℝ) (hb : 0 ≤ b) :
    angularIntegral b ≤ Real.pi / Real.sqrt (1 + b) ∧
      (angularIntegral b = Real.pi / Real.sqrt (1 + b) ↔ b = 0) := by
  have hAnti : StrictAntiOn (fun x ↦ Real.sqrt (1 + x) * angularIntegral x) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · exact fun x hx ↦ (normalized_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      rw [(normalized_deriv x hx.le).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hx) (fourthMoment_pos x))
        (Real.sqrt_pos.2 (by linarith))
  rcases hb.eq_or_lt with rfl | hb'
  · simp [angularIntegral_zero]
  have hlt := hAnti (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show b ∈ Ici 0 from mem_Ici.mpr hb'.le) hb'
  simp only [add_zero, Real.sqrt_one, one_mul, angularIntegral_zero] at hlt
  have hstrict : angularIntegral b < Real.pi / Real.sqrt (1 + b) :=
    (lt_div_iff₀ (Real.sqrt_pos.2 (by linarith))).2 (by simpa [mul_comm] using hlt)
  exact ⟨hstrict.le, ⟨fun h ↦ (hstrict.ne h).elim, fun h ↦ (hb'.ne' h).elim⟩⟩

end
end D5.S3.Analytic.Fourier.SineGaussianIntegral
