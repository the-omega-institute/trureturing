/- GID: D5/S3/Quantum/Analysis/Hankel/CarlemanFourier
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/CarlemanFourier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fourier transforms of the Carleman density and its Gram kernel. -/

import D5.S3.Quantum.Analysis.Hankel.LargeSpacingSymbol
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Fourier transforms of the Carleman density and its Gram kernel. -/

open Filter MeasureTheory Set Real ContinuousLinearMap
open scoped FourierTransform Convolution Real InnerProductSpace Topology

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem two_exterior_denominators_pos {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z) :
    0 < (x + z) * (y + z) := by positivity

/-- The diagonal of the homogeneous exterior Gram. -/
private theorem homogeneous_gram_diagonal {x : ℝ} (hx : 0 < x) :
    (∫ z in Ioi (0 : ℝ), ((x+z)^2)⁻¹) = x⁻¹ := by
  let F (z : ℝ) := -(x + z)⁻¹
  have hd (z : ℝ) (hz : z ∈ Ici (0 : ℝ)) :
      HasDerivAt F (((x+z)^2)⁻¹) z := by
    have hz₀ : 0 ≤ z := hz
    have hxz : x+z ≠ 0 := by positivity
    have hh := ((((hasDerivAt_id z).const_add x).inv hxz).neg)
    convert hh using 1
    · rfl
    · change ((x+z)^2)⁻¹ = -(-1 / (x+z)^2)
      rw [neg_div, neg_neg, one_div]
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hAtTop : Tendsto (fun z : ℝ => x+z) atTop atTop :=
      tendsto_atTop_add_const_left _ x tendsto_id
    have hi : Tendsto (fun z : ℝ => (x+z)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hAtTop
    simpa only [F, neg_zero] using hi.neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun z _ => by positivity) hlim
  simpa [F] using h

/-- A homogeneous exterior map has a logarithmic difference quotient as its Gram kernel. -/
private theorem homogeneous_gram_off_diagonal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    (∫ z in Ioi (0 : ℝ), ((x+z)*(y+z))⁻¹) = log (y / x) / (y-x) := by
  let F (z : ℝ) := (log (x+z) - log (y+z)) / (y-x)
  have hc : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hd (z : ℝ) (hz : z ∈ Ici (0 : ℝ)) :
      HasDerivAt F (((x+z)*(y+z))⁻¹) z := by
    have hz₀ : 0 ≤ z := hz
    have hxz : x + z ≠ 0 := by positivity
    have hyz : y + z ≠ 0 := by positivity
    have h₁ := ((hasDerivAt_id z).const_add x).log hxz
    have h₂ := ((hasDerivAt_id z).const_add y).log hyz
    convert (h₁.sub h₂).div_const (y-x) using 1
    · rfl
    · change ((x+z)*(y+z))⁻¹ = (1/(x+z) - 1/(y+z))/(y-x)
      field_simp
      ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hY : Tendsto (fun z : ℝ => y+z) atTop atTop :=
      tendsto_atTop_add_const_left _ y tendsto_id
    have hinv : Tendsto (fun z : ℝ => (y+z)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hY
    have h0 := tendsto_const_nhds (x := x-y) |>.mul hinv
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.add h0
    have hratio : Tendsto (fun z : ℝ => (x+z)/(y+z)) atTop (𝓝 1) := by
      simp only [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      have hyz : y + z ≠ 0 := by positivity
      field_simp
      ring
    have hlog : Tendsto (fun z : ℝ => log ((x+z)/(y+z))) atTop (𝓝 (log 1)) :=
      (continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [log_one] at hlog
    have hF := hlog.div_const (y-x)
    simp only [zero_div] at hF
    refine hF.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    rw [log_div (by positivity) (by positivity)]
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun z hz => by
    exact inv_nonneg.mpr (two_exterior_denominators_pos hx hy (le_of_lt hz)).le) hlim
  rw [h]
  change 0 - (log (x+0) - log (y+0))/(y-x) = _
  rw [add_zero, add_zero, log_div hy.ne' hx.ne']
  ring

/-- After the logarithmic change of variables, the homogeneous exterior Gram
has the Hankel-study kernel at the difference of the two inward coordinates. -/
private theorem logarithmic_gram_kernel (s t : ℝ) :
    (exp (-(s+t)/2) / (4 * π^2)) *
      (∫ z in Ioi (0 : ℝ), ((exp (-s)+z)*(exp (-t)+z))⁻¹) =
    continuousKernel (s-t) := by
  have hπ : π ≠ 0 := pi_ne_zero
  by_cases hst : s = t
  · subst t
    simp only [← pow_two, homogeneous_gram_diagonal (exp_pos _), sub_self,
      continuousKernel_zero, show -(s+s)/2 = -s by ring]
    field_simp [exp_ne_zero]
  · have hexp : exp (-s) ≠ exp (-t) := fun h => hst (neg_injective (exp_injective h))
    rw [homogeneous_gram_off_diagonal (exp_pos _) (exp_pos _) hexp,
      continuousKernel_of_ne_zero (sub_ne_zero.mpr hst)]
    have hdiff : exp (-t) - exp (-s) = exp (-(s+t)/2) * (2 * sinh ((s-t)/2)) := by
      rw [sinh_eq, show (2 : ℝ) * ((exp ((s-t)/2) - exp (-((s-t)/2)))/2) =
        exp ((s-t)/2) - exp (-((s-t)/2)) by ring, mul_sub, ← exp_add, ← exp_add]
      congr 2
      · ring
      · ring
    rw [hdiff, ← exp_sub, log_exp, show -t - -s = s-t by ring]
    unfold D5.S3.Quantum.Analysis.Hankel.kernel
    have hsinh : sinh ((s-t)/2) ≠ 0 := by
      intro hz
      apply hexp
      apply (sub_eq_zero.mp _).symm
      rw [hdiff, hz, mul_zero, mul_zero]
    field_simp [exp_ne_zero, hsinh]
    ring

private def logistic (x : ℝ) : ℝ := Real.exp x / (1+Real.exp x)

private theorem logistic_pos (x : ℝ) : 0 < logistic x := by
  unfold logistic
  positivity

private theorem logistic_lt_one (x : ℝ) : logistic x < 1 := by
  unfold logistic
  rw [div_lt_one (by positivity)]
  linarith

private theorem one_sub_logistic (x : ℝ) : 1-logistic x = 1/(1+Real.exp x) := by
  unfold logistic
  field_simp
  ring

private theorem logistic_strictMono : StrictMono logistic := by
  intro x y h
  unfold logistic
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [Real.exp_lt_exp.mpr h]

private theorem image_logistic :
    logistic '' (univ : Set ℝ) = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨x, _, rfl⟩
    exact ⟨logistic_pos x, logistic_lt_one x⟩
  · intro ht
    have h₀ : 0 < t := ht.1
    have h₁ : 0 < 1-t := sub_pos.mpr ht.2
    refine ⟨Real.log (t/(1-t)), mem_univ _, ?_⟩
    unfold logistic
    rw [Real.exp_log (div_pos h₀ h₁)]
    field_simp
    ring

private theorem logistic_deriv (x : ℝ) :
    HasDerivAt logistic (logistic x * (1-logistic x)) x := by
  have hd := (Real.hasDerivAt_exp x).div
    ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x))
    (show (1+Real.exp x) ≠ 0 by positivity)
  convert hd using 1
  · rfl
  · rw [one_sub_logistic]
    unfold logistic
    simp only [Pi.add_apply, zero_add]
    field_simp
    ring

private theorem beta_integrand_logistic (z : ℂ) (x : ℝ) :
    (logistic x * (1-logistic x)) •
      ((logistic x : ℂ) ^ (z-1) * (1-(logistic x : ℂ)) ^ ((1-z)-1)) =
    Complex.exp (z*(x : ℂ)) / (1+Real.exp x : ℂ) := by
  let l := Real.log (1+Real.exp x)
  have h₁ : 0 < logistic x := logistic_pos x
  have h₂ : 0 < 1-logistic x := sub_pos.mpr (logistic_lt_one x)
  have h₃ : 0 < 1+Real.exp x := by positivity
  have hq : Real.log (logistic x) = x-l := by
    unfold logistic
    rw [Real.log_div (Real.exp_ne_zero _) h₃.ne', Real.log_exp]
  have hqc : Real.log (1-logistic x) = -l := by
    rw [one_sub_logistic, Real.log_div one_ne_zero h₃.ne', Real.log_one, zero_sub]
  have e₁ : Complex.log (logistic x : ℂ) = ((x-l : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log h₁.le, hq]
  have e₂ : Complex.log (1-(logistic x : ℂ)) = ((-l : ℝ) : ℂ) := by
    have he : 1-(logistic x : ℂ) = ((1-logistic x : ℝ) : ℂ) := by push_cast; ring
    rw [he, ← Complex.ofReal_log h₂.le, hqc]
  have ne₁ : (logistic x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁.ne'
  have ne₂ : (1-(logistic x : ℂ)) ≠ 0 := by exact_mod_cast h₂.ne'
  have es : ((logistic x * (1-logistic x) : ℝ) : ℂ) =
      Complex.exp (((x-l : ℝ) : ℂ) + ((-l : ℝ) : ℂ)) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      ← hq, ← hqc, Real.exp_log h₁, Real.exp_log h₂, Complex.ofReal_mul]
  have he : Complex.exp ((l : ℝ) : ℂ) = (1+Real.exp x : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log h₃]
    push_cast
    rfl
  rw [Complex.real_smul, es, Complex.cpow_def_of_ne_zero ne₁,
    Complex.cpow_def_of_ne_zero ne₂, e₁, e₂,
    ← Complex.exp_add, ← Complex.exp_add, ← he, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- The logistic change of variable computes the complex beta integral on the whole line. -/
private theorem logistic_betaIntegral (z : ℂ) :
    (∫ x : ℝ, Complex.exp (z*(x : ℂ)) / (1+Real.exp x : ℂ)) =
      Complex.betaIntegral z (1-z) := by
  let g (t : ℝ) : ℂ := (t : ℂ) ^ (z-1) * (1-(t : ℂ)) ^ ((1-z)-1)
  have h := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ))
    MeasurableSet.univ (fun x _ => (logistic_deriv x).hasDerivWithinAt)
    logistic_strictMono.injective.injOn g
  rw [image_logistic, setIntegral_univ] at h
  unfold Complex.betaIntegral
  change _ = ∫ t in (0 : ℝ)..1, g t
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, h]
  apply integral_congr_ae
  filter_upwards with x
  rw [abs_of_nonneg (mul_nonneg (logistic_pos x).le (sub_nonneg.mpr (logistic_lt_one x).le))]
  exact (beta_integrand_logistic z x).symm

/-- The scalar convolution kernel before forming the logarithmic Gram operator. -/
private def carlemanDensity (x : ℝ) : ℝ := 1 / (4*π*cosh (x/2))

private theorem fourier_carleman_integrand (ξ x : ℝ) :
    (carlemanDensity x : ℂ) * Complex.exp (-(ξ : ℂ)*(x : ℂ)*Complex.I) =
      (1/(2*π) : ℂ) * (Complex.exp ((1/2-(ξ : ℂ)*Complex.I)*(x : ℂ)) /
        (1+(Real.exp x : ℂ))) := by
  have hexp : Real.exp (x/2) * Real.exp (x/2) = Real.exp x := by
    rw [← Real.exp_add, add_halves]
  have hcos : 2*cosh (x/2)*Real.exp (x/2) = 1+Real.exp x := by
    rw [Real.cosh_eq, show - (x/2) = -(x/2) from rfl, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    nlinarith only [hexp]
  have he : Complex.exp ((1/2-(ξ : ℂ)*Complex.I)*(x : ℂ)) =
      (Real.exp (x/2) : ℂ) * Complex.exp (-(ξ : ℂ)*(x : ℂ)*Complex.I) := by
    rw [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat, ← Complex.exp_add]
    congr 1
    ring
  rw [he]
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hcos
  push_cast at hc
  unfold carlemanDensity
  push_cast
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hco : (Real.cosh (x/2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cosh_pos _).ne'
  push_cast at hco
  rw [← hc]
  field_simp [hp,hco,Complex.exp_ne_zero]
  ring

/-- Fourier transform with phase (e^{-i ξ x}) of the exact Carleman density. -/
private theorem carlemanDensity_fourier (ξ : ℝ) :
    (∫ x : ℝ, (carlemanDensity x : ℂ) * Complex.exp (-(ξ : ℂ)*(x : ℂ)*Complex.I)) =
      ((1/(2*cosh (π*ξ)) : ℝ) : ℂ) := by
  let z : ℂ := 1/2-(ξ : ℂ)*Complex.I
  have hz : z.re = 1/2 := by
    dsimp [z]
    norm_num [Complex.mul_re, Complex.div_re]
  have hz' : (1-z).re = 1/2 := by rw [Complex.sub_re, Complex.one_re,hz]; norm_num
  calc
    _ = (1/(2*π) : ℂ) * ∫ x : ℝ, Complex.exp (z*(x : ℂ)) / (1+(Real.exp x : ℂ)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fourier_carleman_integrand ξ)
    _ = (1/(2*π) : ℂ) * Complex.betaIntegral z (1-z) := by rw [logistic_betaIntegral]
    _ = _ := by
      have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := z) (t := 1-z)
        (by rw [hz]; norm_num) (by rw [hz']; norm_num)
      rw [show z+(1-z) = 1 by ring, Complex.Gamma_one, one_mul,
        Complex.Gamma_mul_Gamma_one_sub] at hbeta
      rw [← hbeta]
      have hs : Complex.sin (π*z) = (cosh (π*ξ) : ℂ) := by
        have e : π*z = (π/2 : ℂ) - (π*(ξ : ℂ))*Complex.I := by dsimp [z]; ring
        rw [e, Complex.sin_pi_div_two_sub, Complex.cos_mul_I]
        norm_cast
      rw [hs]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero,
        Complex.ofReal_ne_zero.mpr (cosh_pos (π*ξ)).ne']

private theorem density_evaluation (s x : ℝ) :
    carlemanDensity (s+x) = exp (-s/2) * exp (x/2) / (2*π*(exp (-s)+exp x)) := by
  have hc : (2*cosh ((s+x)/2))*exp (-s/2)*exp (x/2) = exp (-s)+exp x := by
    rw [Real.cosh_eq, show (2 : ℝ)*((exp ((s+x)/2)+exp (-((s+x)/2)))/2) =
        exp ((s+x)/2)+exp (-((s+x)/2)) by ring, add_mul, add_mul,
      ← exp_add, ← exp_add, ← exp_add, ← exp_add]
    rw [show (s+x)/2 + -s/2 + x/2 = x by ring,
      show -((s+x)/2) + -s/2 + x/2 = -s by ring, add_comm (exp x)]
  unfold carlemanDensity
  rw [← hc]
  field_simp [pi_ne_zero, (cosh_pos ((s+x)/2)).ne', exp_ne_zero]
  ring

/-- The whole-line Gram of the translated Carleman kernels is precisely the
homogeneous exterior Gram integral in the original half-line coordinates. -/
private theorem carlemanDensity_gram (s t : ℝ) :
    (∫ x : ℝ, carlemanDensity (s+x) * carlemanDensity (t+x)) =
      (exp (-(s+t)/2)/(4*π^2)) *
        (∫ z in Ioi (0 : ℝ), ((exp (-s)+z)*(exp (-t)+z))⁻¹) := by
  let g (z : ℝ) := ((exp (-s)+z)*(exp (-t)+z))⁻¹
  have hstep := MeasureTheory.integral_comp_exp g
  rw [← hstep, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [density_evaluation, density_evaluation]
  change _ = (exp (-(s+t)/2) / (4*π^2)) *
    (exp x * ((exp (-s)+exp x)*(exp (-t)+exp x))⁻¹)
  have h₁ : exp (-s/2) * exp (-t/2) = exp (-(s+t)/2) := by rw [← exp_add]; congr 1; ring
  have h₂ : exp (x/2)*exp (x/2) = exp x := by rw [← exp_add, add_halves]
  have he : exp (-s/2) * exp (x/2) * (exp (-t/2) * exp (x/2)) =
      exp (-(s+t)/2) * exp x := by
    rw [show exp (-s/2) * exp (x/2) * (exp (-t/2) * exp (x/2)) =
      (exp (-s/2) * exp (-t/2)) * (exp (x/2) * exp (x/2)) by ring, h₁, h₂]
  rw [div_mul_div_comm, he]
  have hden : 2*π*(exp (-s)+exp x) * (2*π*(exp (-t)+exp x)) =
      (4*π^2)*((exp (-s)+exp x)*(exp (-t)+exp x)) := by ring
  rw [hden, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
  ring

/-- The square of the Carleman multiplier in angular-frequency normalization. -/
def carlemanSpectrum (ξ : ℝ) : ℝ := 1 / (4 * cosh (π * ξ)^2)

private def densityComplex (x : ℝ) : ℂ := carlemanDensity x

private theorem densityComplex_integrable : Integrable densityComplex := by
  have h := carlemanDensity_fourier 0
  have hv : (∫ x, densityComplex x) = (1/2 : ℂ) := by
    simpa [densityComplex] using h
  by_contra! h
  rw [integral_undef h] at hv
  norm_num at hv

/-- Whole-line logarithmic Gram kernel as the convolution of the Carleman density with itself. -/
private def carlemanGramComplex (w : ℝ) : ℂ :=
  ∫ x, densityComplex (w+x) * densityComplex x

private theorem densityComplex_even (x : ℝ) : densityComplex (-x) = densityComplex x := by
  unfold densityComplex carlemanDensity
  rw [neg_div, cosh_neg]

private theorem gram_eq_convolution :
    carlemanGramComplex = densityComplex ⋆[mul ℂ ℂ] densityComplex := by
  funext w
  change (∫ x, densityComplex (w+x)*densityComplex x) =
      ∫ x, densityComplex x * densityComplex (w-x)
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  simp only [sub_eq_add_neg, densityComplex_even, mul_comm]

private theorem densityComplex_fourier (ξ : ℝ) :
    𝓕 densityComplex (ξ/(2*π)) = ((1/(2*cosh (π*ξ)) : ℝ) : ℂ) := by
  rewrite [Real.fourier_eq', ← carlemanDensity_fourier]
  apply integral_congr_ae
  filter_upwards with x
  have he : -2*π*⟪x, ξ/(2*π)⟫_ℝ = -ξ*x := by
    rw [Real.inner_apply]
    field_simp [pi_ne_zero]
  rw [he, Complex.ofReal_mul, Complex.ofReal_neg]
  simp only [densityComplex, smul_eq_mul, mul_comm]

/-- The exact whole-line Fourier multiplier in the angular frequency normalization. -/
private theorem carlemanGramComplex_fourier (ξ : ℝ) :
    𝓕 carlemanGramComplex (ξ/(2*π)) = (carlemanSpectrum ξ : ℂ) := by
  rw [gram_eq_convolution, Real.fourier_mul_convolution_eq densityComplex_integrable
    densityComplex_integrable, densityComplex_fourier]
  unfold carlemanSpectrum
  push_cast
  ring

private theorem carlemanGramComplex_eq_kernel (w : ℝ) :
    carlemanGramComplex w = (continuousKernel w : ℂ) := by
  calc
    _ = ((∫ x, carlemanDensity (w+x)*carlemanDensity x : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with x
      exact (Complex.ofReal_mul _ _).symm
    _ = _ := by
      have h := (carlemanDensity_gram w 0).trans (logarithmic_gram_kernel w 0)
      change ((∫ x, carlemanDensity (w+x)*carlemanDensity x : ℝ) : ℂ) =
        (continuousKernel w : ℂ)
      simpa only [zero_add, sub_zero] using congrArg Complex.ofReal h

/-- Fourier transform of the continuous Hankel kernel at angular frequency ξ. -/
theorem continuousKernel_fourier (ξ : ℝ) :
    𝓕 (fun w : ℝ => (continuousKernel w : ℂ)) (ξ / (2 * π)) =
      (carlemanSpectrum ξ : ℂ) := by
  simpa only [← carlemanGramComplex_eq_kernel] using carlemanGramComplex_fourier ξ

end
end D5.S3.Quantum.Analysis.Hankel
