/- GID: D5/S3/Analytic/Bessel/FixedOrderAsymptotic
   generality: G
   mirror-B: D5/B/S3/Analytic/Bessel/FixedOrderAsymptotic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The fixed real order modified Bessel integral has its Gaussian leading coefficient at positive infinity. -/

import D5.S3.Analytic.GammaGammaNBU.Result
import D5.S3.TotalVariation.Asymptotics.GaussianCoshKernel
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A Gaussian rescaling gives the leading large-argument coefficient of the modified
Bessel function of the second kind at every fixed real order. -/

open Filter MeasureTheory Real Set
open scoped Topology
open D5.S3.Analytic.GammaGammaNBU.Result (besselK)
open D5.S3.TotalVariation.Asymptotics.GaussianCoshKernel (cosh_quadratic_lower)

namespace D5.S3.Analytic.Bessel.FixedOrderAsymptotic

noncomputable section

private def rescaledKernel (ν z y : ℝ) : ℝ :=
  exp (-z * (cosh ((√z)⁻¹ * y) - 1)) * cosh (ν * ((√z)⁻¹ * y))

private lemma inv_sqrt_tendsto_zero :
    Tendsto (fun z : ℝ => (√z)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop

private lemma cosh_scale_limit (y : ℝ) :
    Tendsto (fun z : ℝ => z * (cosh ((√z)⁻¹ * y) - 1)) atTop (𝓝 (y ^ 2 / 2)) := by
  by_cases hy : y = 0
  · subst y
    simp
  let x (z : ℝ) : ℝ := (√z)⁻¹ * y / 2
  have hx : Tendsto x atTop (𝓝 0) := by
    simpa [x] using (inv_sqrt_tendsto_zero.mul_const y).div_const 2
  have hpunctured : Tendsto x atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    simpa [x] using div_ne_zero (mul_ne_zero (inv_ne_zero (sqrt_pos.2 hz).ne') hy)
      (by norm_num : (2 : ℝ) ≠ 0)
  have hderiv : HasDerivAt sinh (1 : ℝ) 0 := by simpa using hasDerivAt_sinh 0
  have hratio : Tendsto (fun u : ℝ => sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_comm] using hderiv.tendsto_slope_zero
  have hlimit : Tendsto (fun z => (sinh (x z) / x z) ^ 2 * (y ^ 2 / 2))
      atTop (𝓝 (y ^ 2 / 2)) := by
    simpa only [Function.comp_apply, one_pow, one_mul] using
      ((hratio.comp hpunctured).pow 2).mul_const (y ^ 2 / 2)
  refine hlimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hs : √z ≠ 0 := (sqrt_pos.2 hz).ne'
  have hsq : (√z) ^ 2 = z := sq_sqrt hz.le
  have hx2 : 2 * x z = (√z)⁻¹ * y := by dsimp [x]; ring
  rw [← hx2, cosh_two_mul, cosh_sq]
  change (sinh (x z) / ((√z)⁻¹ * y / 2)) ^ 2 * (y ^ 2 / 2) =
    z * (sinh (x z) ^ 2 + 1 + sinh (x z) ^ 2 - 1)
  conv_rhs => arg 1; rw [← hsq]
  field_simp
  ring

private lemma rescaledKernel_limit (ν y : ℝ) :
    Tendsto (fun z => rescaledKernel ν z y) atTop (𝓝 (exp (-(y ^ 2 / 2)))) := by
  have hcosh : Tendsto (fun z : ℝ => cosh (ν * ((√z)⁻¹ * y))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((continuous_cosh.tendsto (ν * ((0 : ℝ) * y))).comp
      ((inv_sqrt_tendsto_zero.mul_const y).const_mul ν))
  have hexp := (Real.continuous_exp.tendsto (-(y ^ 2 / 2))).comp (cosh_scale_limit y).neg
  simpa [rescaledKernel, Function.comp_def, neg_mul] using hexp.mul hcosh

private lemma rescaledKernel_bound (ν z y : ℝ) (hz : 1 ≤ z) (hy : 0 < y) :
    ‖rescaledKernel ν z y‖ ≤ exp (ν ^ 2) * exp (-(1 / 4) * y ^ 2) := by
  have hz' : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hsqrt : 0 < √z := sqrt_pos.2 hz'
  have hsq : (√z) ^ 2 = z := sq_sqrt hz'.le
  have hscale : z * ((√z)⁻¹ * y) ^ 2 = y ^ 2 := by
    conv_lhs => arg 1; rw [← hsq]
    field_simp
  have hx : 0 ≤ (√z)⁻¹ * y := mul_nonneg (inv_nonneg.mpr hsqrt.le) hy.le
  have hinv : (√z)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by simpa using (sqrt_le_sqrt hz))
  have hxy : (√z)⁻¹ * y ≤ y := by simpa using mul_le_mul_of_nonneg_right hinv hy.le
  have hgaussian : -z * (cosh ((√z)⁻¹ * y) - 1) ≤ -(y ^ 2 / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left (cosh_quadratic_lower ((√z)⁻¹ * y)) hz'.le]
  have hcosh : cosh (ν * ((√z)⁻¹ * y)) ≤ exp (|ν| * y) := by
    have habs : |ν * ((√z)⁻¹ * y)| ≤ |ν| * y := by
      rw [abs_mul, abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
    have hp := le_trans (le_abs_self _) habs
    have hn := le_trans (neg_le_abs _) habs
    rw [cosh_eq]
    linarith [exp_le_exp.mpr hp, exp_le_exp.mpr hn]
  rw [Real.norm_of_nonneg (by unfold rescaledKernel; positivity), rescaledKernel]
  calc
    _ ≤ exp (-(y ^ 2 / 2)) * exp (|ν| * y) :=
      mul_le_mul (exp_le_exp.mpr hgaussian) hcosh (cosh_pos _).le (exp_pos _).le
    _ ≤ exp (ν ^ 2) * exp (-(1 / 4) * y ^ 2) := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      nlinarith [sq_nonneg (y / 2 - |ν|), sq_abs ν]

private lemma scaled_integral (ν z : ℝ) (hz : 0 < z) :
    (∫ y in Ioi (0 : ℝ), rescaledKernel ν z y) = √z * exp z * besselK ν z := by
  have hs := sqrt_pos.2 hz
  let f (t : ℝ) := exp (-z * cosh t) * cosh (ν * t)
  calc
    _ = exp z * (∫ y in Ioi (0 : ℝ), f ((√z)⁻¹ * y)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      simp only [rescaledKernel, f, ← mul_assoc, ← exp_add]
      congr 2 <;> ring
    _ = √z * exp z * besselK ν z := by
      rw [integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hs)]
      simp [f, besselK, smul_eq_mul, mul_assoc, mul_comm]

/-- The leading term of DLMF 10.40.2 on the positive real axis for fixed real order. -/
theorem fixed_order_besselK_leading (ν : ℝ) :
    Tendsto (fun z : ℝ => √z * exp z * besselK ν z) atTop (𝓝 (√(π / 2))) := by
  have hlim : Tendsto (fun z : ℝ => ∫ y in Ioi (0 : ℝ), rescaledKernel ν z y) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), exp (-(y^2 / 2)))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioi (0 : ℝ))) (fun y => exp (ν ^ 2) * exp (-(1 / 4) * y ^ 2))
    · exact Eventually.of_forall fun z => by unfold rescaledKernel; fun_prop
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact rescaledKernel_bound ν z y hz hy
    · exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/4)).const_mul _).integrableOn
    · exact Eventually.of_forall (rescaledKernel_limit ν)
  have hg : (∫ y in Ioi (0 : ℝ), exp (-(y^2 / 2))) = √(π / 2) := by
    calc
      _ = ∫ y in Ioi (0 : ℝ), exp (-(1 / 2 : ℝ) * y ^ 2) := by
        congr 1
        ext y
        congr 1
        ring
      _ = _ := by
        rw [integral_gaussian_Ioi]
        have hs : √(π / (1 / 2 : ℝ)) = 2 * √(π / 2) := by
          apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
          nlinarith [sq_sqrt (show 0 ≤ π / (1 / 2 : ℝ) by positivity),
            sq_sqrt (show 0 ≤ π / 2 by positivity)]
        linarith
  rw [hg] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  exact scaled_integral ν z hz

end

end D5.S3.Analytic.Bessel.FixedOrderAsymptotic
