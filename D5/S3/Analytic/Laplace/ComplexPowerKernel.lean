/- GID: D5/S3/Analytic/Laplace/ComplexPowerKernel
   generality: G
   mirror-B: D5/B/S3/Analytic/Laplace/ComplexPowerKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Gamma.Basic]
   utility: none
   digest: The complex Laplace power integral and its nonzero imaginary Abel limit. -/

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.Laplace.ComplexPowerKernel

private theorem real_bound_integrable {p c : ℝ} (hp : -1 < p) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ p * Real.exp (-c * x)) (Ioi 0) := by
  simpa only [Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hp zero_lt_one hc

private theorem kernel_norm (p z : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ p * Complex.exp (-z * x)‖ =
      x ^ p.re * Real.exp (-z.re * x) := by
  simp [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp, Complex.mul_re]

private theorem kernel_aeStronglyMeasurable (p z : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ p * Complex.exp (-z * x))
      (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  apply ContinuousOn.mul
  · apply continuousOn_of_forall_continuousAt
    intro x hx
    exact (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx)).comp
      Complex.continuous_ofReal.continuousAt
  · fun_prop

private theorem cpower_laplace_differentiableAt {p z : ℂ}
    (hp : -1 < p.re) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w : ℂ => ∫ x : ℝ in Ioi 0,
      (x : ℂ) ^ p * Complex.exp (-w * x)) z := by
  let F (w : ℂ) (x : ℝ) := (x : ℂ) ^ p * Complex.exp (-w * x)
  let F' (w : ℂ) (x : ℝ) := -(x : ℂ) * F w x
  obtain ⟨c, hc, hcz⟩ := exists_between hz
  have hs : {w : ℂ | c < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hcz
  have hFint : IntegrableOn (F z) (Ioi 0) :=
    (real_bound_integrable hp hz).mono' (kernel_aeStronglyMeasurable p z) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (kernel_norm p z hx).le)
  have hF'meas : AEStronglyMeasurable (F' z) (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.neg.aestronglyMeasurable).mul (kernel_aeStronglyMeasurable p z)
  have hFbound := real_bound_integrable (p := p.re + 1) (c := c) (by linarith) hc
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    hs (.of_forall (kernel_aeStronglyMeasurable p)) hFint hF'meas ?_ hFbound ?_).2
  · exact hd.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro w hw
    change c < w.re at hw
    dsimp only [F', F]
    rw [norm_mul, norm_neg, Complex.norm_of_nonneg hx.le, kernel_norm p w hx,
      Real.rpow_add hx, Real.rpow_one]
    rw [← mul_assoc, mul_comm x (x ^ p.re)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg hx.le _) hx.le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) hx.le)
  · filter_upwards [] with x
    intro w _
    have h := (((hasDerivAt_id w).neg.mul_const (x : ℂ)).cexp).const_mul ((x : ℂ) ^ p)
    convert h using 1
    · rfl
    · change -(x : ℂ) * ((x : ℂ) ^ p * Complex.exp (-w * x)) = _
      simp only [Pi.neg_apply, id_eq]
      ring

/-- The Laplace integral of a principal complex power on the right half-plane. -/
theorem integral_cpow_mul_exp_neg_mul_complex_Ioi {a z : ℂ}
    (ha : 0 < a.re) (hz : 0 < z.re) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (a - 1) * Complex.exp (-z * x)) =
      z ^ (-a) * Complex.Gamma a := by
  let f (z : ℂ) := ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (a - 1) * Complex.exp (-z * x)
  let g (z : ℂ) := z ^ (-a) * Complex.Gamma a
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ f U := DifferentiableOn.analyticOnNhd (fun w hw =>
    (cpower_laplace_differentiableAt (p := a - 1) (by simpa using ha) hw).differentiableWithinAt) hU
  have hg : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    exact ((differentiableAt_id.cpow_const (c := -a)
      (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).mul_const _).differentiableWithinAt
  have hreal (r : ℝ) (hr : 0 < r) : f r = g r := by
    dsimp [f, g]
    simpa only [neg_mul, one_div, Complex.inv_cpow_ofReal_nonneg hr.le, Complex.cpow_neg] using
      Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr
  have hc : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact (continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with r hr
    simpa using hr.ne'
  have heq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), f w = g w := hc.frequently (by
    refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with r hr
    exact hreal r (zero_lt_one.trans hr))
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf hg
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U] : (1 : ℂ) ∈ U) heq hz

/-- Its right-hand Abel limit at a nonzero imaginary scale. -/
theorem tendsto_cpow_laplace_imaginary {a : ℂ} (ha : 0 < a.re) {d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (a - 1) *
      Complex.exp (-((ε : ℂ) + (d : ℂ) * I) * x)) (𝓝[>] 0)
      (𝓝 (((d : ℂ) * I) ^ (-a) * Complex.Gamma a)) := by
  have hslit : (d : ℂ) * I ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hd))
  have ht : Tendsto (fun ε : ℝ => (ε : ℂ) + (d : ℂ) * I) (𝓝[>] 0) (𝓝 ((d : ℂ) * I)) := by
    have h : ContinuousAt (fun ε : ℝ => (ε : ℂ) + (d : ℂ) * I) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  refine (((continuousAt_cpow_const (b := -a) hslit).tendsto.comp ht).mul_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  exact (integral_cpow_mul_exp_neg_mul_complex_Ioi ha (by simpa using hε)).symm

end D5.S3.Analytic.Laplace.ComplexPowerKernel
