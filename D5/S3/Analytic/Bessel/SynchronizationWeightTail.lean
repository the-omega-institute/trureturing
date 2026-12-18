/- GID: D5/S3/Analytic/Bessel/SynchronizationWeightTail
   generality: G
   mirror-B: D5/B/S3/Analytic/Bessel/SynchronizationWeightTail
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The positive-lag tail of the synchronization weight is a scaled first-order modified Bessel integral. -/

import D5.S3.Analytic.GammaGammaNBU.Result
import D5.S3.TotalVariation.Asymptotics.GaussianCoshKernel
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! The native synchronization weight has an exact modified Bessel tail at positive lag. -/

open Filter MeasureTheory Real Set
open D5.S3.Analytic.GammaGammaNBU.Result (besselK)
open D5.S3.TotalVariation.Asymptotics.GaussianCoshKernel (cosh_quadratic_lower)

namespace D5.S3.Analytic.Bessel.SynchronizationWeightTail

noncomputable section

private def speedNorm (B u : ℝ) : ℝ := √(B ^ 2 + u ^ 2)

private theorem speedNorm_pos {B : ℝ} (hB : 0 < B) (u : ℝ) :
    0 < speedNorm B u := by
  unfold speedNorm
  positivity

private theorem le_speedNorm (B u : ℝ) : u ≤ speedNorm B u := by
  unfold speedNorm
  calc
    u ≤ |u| := le_abs_self u
    _ = √(u ^ 2) := (sqrt_sq_eq_abs u).symm
    _ ≤ √(B ^ 2 + u ^ 2) := sqrt_le_sqrt (by nlinarith [sq_nonneg B])

private def tailKernel (B t u : ℝ) : ℝ :=
  speedNorm B u * exp (-(speedNorm B u) * t)

private theorem tailKernel_nonneg (B t u : ℝ) : 0 ≤ tailKernel B t u := by
  unfold tailKernel speedNorm
  positivity

private theorem speedIntegral_integrable (B : ℝ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun u => exp (-(speedNorm B u) * R)) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (a := -R) (neg_neg_of_pos hR) 0).mono'
    (by unfold speedNorm; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (exp_pos _).le]
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right (le_speedNorm B u) hR.le]

private theorem integral_tailKernel {B : ℝ} (hB : 0 < B) (R u : ℝ) :
    (∫ t in Ioi R, tailKernel B t u) = exp (-(speedNorm B u) * R) := by
  have hs := speedNorm_pos hB u
  simp only [tailKernel, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hs)]
  field_simp

private theorem tailKernel_prod_integrable {B R : ℝ} (hB : 0 < B) (hR : 0 < R) :
    Integrable (fun p : ℝ × ℝ => tailKernel B p.1 p.2)
      ((volume.restrict (Ioi R)).prod (volume.restrict (Ioi 0))) := by
  apply (integrable_prod_iff' (by unfold tailKernel speedNorm; fun_prop)).2
  refine ⟨Eventually.of_forall (fun u => ?_), ?_⟩
  · simpa only [tailKernel] using (integrableOn_exp_mul_Ioi (a := -(speedNorm B u))
      (neg_neg_of_pos (speedNorm_pos hB u)) R).const_mul (speedNorm B u)
  · apply (speedIntegral_integrable B hR).congr
    filter_upwards with u
    simpa only [Real.norm_of_nonneg (tailKernel_nonneg B _ u)] using
      (integral_tailKernel hB R u).symm

private theorem speedNorm_sinh {B : ℝ} (hB : 0 < B) (v : ℝ) :
    speedNorm B (B * sinh v) = B * cosh v := by
  unfold speedNorm
  rw [← sqrt_sq (mul_nonneg hB.le (cosh_pos _).le)]
  congr 1
  nlinarith [show B ^ 2 * cosh v ^ 2 = B ^ 2 * (sinh v ^ 2 + 1) by rw [cosh_sq]]

private theorem sinh_bessel_integrable {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun v => exp (-c * cosh v) * cosh v) (Ioi 0) := by
  refine ((integrable_exp_neg_mul_sq (b := c / 4) (by positivity)).integrableOn.const_mul
    (2 / c)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.norm_of_nonneg (by positivity)]
  have he : cosh v ≤ (2 / c) * exp (c / 2 * cosh v) := by
    apply (mul_le_mul_iff_right₀ (half_pos hc)).mp
    have h := add_one_le_exp (c / 2 * cosh v)
    calc
      c / 2 * cosh v ≤ exp (c / 2 * cosh v) := by linarith
      _ = c / 2 * ((2 / c) * exp (c / 2 * cosh v)) := by field_simp
  calc
    _ ≤ exp (-(c / 2) * cosh v) * (2 / c) := by
      calc
        exp (-c * cosh v) * cosh v
            ≤ exp (-c * cosh v) * ((2 / c) * exp (c / 2 * cosh v)) :=
          mul_le_mul_of_nonneg_left he (exp_pos _).le
        _ = _ := by
          have harg : -c * cosh v + c / 2 * cosh v = -(c / 2) * cosh v := by ring
          rw [← harg, exp_add]
          ring
    _ ≤ _ := by
      rw [mul_comm _ (2 / c)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (cosh_quadratic_lower v)
        (show 0 ≤ c / 2 by positivity)
      nlinarith

private theorem speedIntegral_bessel {B R : ℝ} (hB : 0 < B) (hR : 0 < R) :
    (∫ u in Ioi 0, exp (-(speedNorm B u) * R)) = B * besselK 1 (B * R) := by
  let f (v : ℝ) := B * sinh v
  let g (u : ℝ) := exp (-(speedNorm B u) * R)
  have hEnd : Tendsto f atTop atTop := by
    apply tendsto_atTop_atTop_of_monotone
    · intro x y hxy
      exact mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr hxy) hB.le
    · intro y
      refine ⟨arsinh (y / B), ?_⟩
      dsimp [f]
      rw [sinh_arsinh]
      field_simp
      exact le_rfl
  have h₁ : IntegrableOn g (f '' Ici 0) := by
    apply ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (speedIntegral_integrable B hR)).mono_set
    rintro _ ⟨v, hv, rfl⟩
    exact mul_nonneg hB.le (sinh_nonneg_iff.mpr hv)
  have hcomp (v : ℝ) : (g ∘ f) v * (B * cosh v) =
      B * (exp (-(B * R) * cosh v) * cosh v) := by
    simp only [Function.comp_apply, f, g, speedNorm_sinh hB]
    have harg : -(B * cosh v) * R = -(B * R) * cosh v := by ring
    rw [harg]
    ring
  have h₂ : IntegrableOn (fun v => (g ∘ f) v * (B * cosh v)) (Ici 0) := by
    simp_rw [hcomp]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      ((sinh_bessel_integrable (mul_pos hB hR)).const_mul B)
  have hs := integral_comp_mul_deriv_Ioi
    (f := f) (f' := fun v => B * cosh v) (g := g) (a := 0)
    (by unfold f; fun_prop) hEnd
    (fun v _ => ((hasDerivAt_sinh v).const_mul B).hasDerivWithinAt)
    (by unfold g speedNorm; fun_prop) h₁ h₂
  rw [show f 0 = 0 by simp [f]] at hs
  simp_rw [hcomp, integral_const_mul] at hs
  simpa [besselK, g] using hs.symm

/-- The original speed integral whose tail controls the lag coefficient. -/
def synchronizationWeight (B t : ℝ) : ℝ := 2 / π * ∫ u in Ioi 0, tailKernel B t u

/-- The exact tail starting at a positive lag for a positive speed cap. -/
theorem synchronizationWeight_tail {B R : ℝ} (hB : 0 < B) (hR : 0 < R) :
    IntegrableOn (synchronizationWeight B) (Ioi R) ∧
      (∫ t in Ioi R, synchronizationWeight B t) = (2 * B / π) * besselK 1 (B * R) := by
  have hj := tailKernel_prod_integrable hB hR
  refine ⟨hj.integral_prod_left.const_mul _, ?_⟩
  calc
    _ = 2 / π * ∫ u in Ioi 0, exp (-(speedNorm B u) * R) := by
      simp only [synchronizationWeight, integral_const_mul]
      congr 1
      rw [integral_integral_swap (f := tailKernel B) hj]
      exact setIntegral_congr_fun measurableSet_Ioi (fun u _ => integral_tailKernel hB R u)
    _ = _ := by
      rw [speedIntegral_bessel hB hR]
      ring

end

end D5.S3.Analytic.Bessel.SynchronizationWeightTail
