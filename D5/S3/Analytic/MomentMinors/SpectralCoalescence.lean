/- GID: D5/S3/Analytic/MomentMinors/SpectralCoalescence
   generality: G
   mirror-B: D5/B/S3/Analytic/MomentMinors/SpectralCoalescence
   mirror-E: none(waiver:three-point-spectral-coalescence)
   anchors: []
   utility: none
   digest: The normalized three-point spectral determinant converges to the centered curvature. -/
module

public import D5.S3.Analytic.MomentMinors.SpectralMomentRecovery
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Coalescence of a spectral three-point reading -/

open Asymptotics Filter MeasureTheory Set
open scoped Topology Matrix BigOperators ComplexConjugate Asymptotics

namespace D5.S3.Analytic.MomentMinors.SpectralCoalescence

open SpectralMomentRecovery

@[expose] public section

noncomputable section

/-- The characteristic-function determinant at probes zero, t minus half the separation,
and t plus half the separation. -/
def threePointDeterminant (μ : Measure ℝ) (t h : ℝ) : ℂ :=
  let probes : Fin 3 → ℝ := ![0, t - h / 2, t + h / 2]
  (Matrix.of fun i j => charFun μ (probes j - probes i)).det

private theorem determinant_factorization (a b c : ℂ) :
    (!![1, a, b; conj a, 1, c; conj b, conj c, 1] : Matrix (Fin 3) (Fin 3) ℂ).det =
      (((1 - Complex.normSq a) * (1 - Complex.normSq c) -
        Complex.normSq (b - a * c) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.det_fin_three, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im] <;> ring

private theorem three_point_factorization (μ : Measure ℝ) [IsProbabilityMeasure μ] (t h : ℝ) :
    threePointDeterminant μ t h =
      (((1 - Complex.normSq (charFun μ (t - h / 2))) * (1 - Complex.normSq (charFun μ h)) -
        Complex.normSq (charFun μ (t + h / 2) -
          charFun μ (t - h / 2) * charFun μ h) : ℝ) : ℂ) := by
  let a := charFun μ (t - h / 2)
  let b := charFun μ (t + h / 2)
  let c := charFun μ h
  have h12 : (t + h / 2) - (t - h / 2) = h := by ring
  have h21 : (t - h / 2) - (t + h / 2) = -h := by ring
  have h10 : charFun μ (h / 2 - t) = conj (charFun μ (t - h / 2)) := by
    rw [show h / 2 - t = -(t - h / 2) by ring, charFun_neg]
  have h20 : charFun μ (-(h / 2) + -t) = conj (charFun μ (t + h / 2)) := by
    rw [show -(h / 2) + -t = -(t + h / 2) by ring, charFun_neg]
  unfold threePointDeterminant
  dsimp only
  rw [show (Matrix.of fun i j : Fin 3 =>
      charFun μ (![0, t - h / 2, t + h / 2] j - ![0, t - h / 2, t + h / 2] i)) =
      (!![1, a, b; conj a, 1, c; conj b, conj c, 1] : Matrix (Fin 3) (Fin 3) ℂ) by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a, b, c, h10, h12, h20, h21, zero_sub, charFun_neg, charFun_zero]]
  exact determinant_factorization a b c

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem centered_first_derivative (hm : MemLp id 2 μ) (hc : moment μ 1 = 0) :
    deriv (charFun μ) 0 = 0 := by
  have hm1 : MemLp id (1 : ℕ) μ := hm.mono_exponent (by norm_num)
  have h := iteratedDeriv_charFun_zero (n := 1) hm1
  have hc' : (∫ x : ℝ, x ∂μ) = 0 := by simpa [moment] using hc
  simpa [iteratedDeriv_one, hc'] using h

private theorem second_taylor (hm : MemLp id 2 μ) (hc : moment μ 1 = 0) (h : ℝ) :
    taylorWithinEval (charFun μ) 2 univ 0 h =
      1 - (h : ℂ)^2 * (moment μ 2 : ℂ) / 2 := by
  rw [taylorWithinEval_charFun_zero (n := 2) hm]
  have hc' : (∫ x : ℝ, x ∂μ) = 0 := by simpa [moment] using hc
  have hI : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  simp [Finset.sum_range_succ, hc', moment]
  ring_nf
  rw [hI]
  ring

private theorem quadratic_defect (hm : MemLp id 2 μ) (hc : moment μ 1 = 0) :
    Tendsto (fun h : ℝ => (1 - charFun μ h) / (h : ℂ)^2) (𝓝[≠] (0 : ℝ))
      (𝓝 ((moment μ 2 : ℂ) / 2)) := by
  have h := taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun (n := 2) hm)
  simp only [second_taylor hm hc, sub_zero] at h
  have hr :
      (fun h : ℝ => charFun μ h - (1 - (h : ℂ)^2 * (moment μ 2 : ℂ) / 2)) =o[𝓝 (0 : ℝ)]
      (fun h : ℝ => (h : ℂ)^2) := by
    rw [← isLittleO_norm_right] at h ⊢
    simpa [norm_pow] using h
  have ht := hr.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hp := (tendsto_const_nhds.sub ht : Tendsto _ _ (𝓝 ((moment μ 2 : ℂ) / 2 - 0)))
  rw [sub_zero] at hp
  refine hp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast (show h ≠ 0 from hh)
  field_simp [hh']
  ring

private theorem power_defect (hm : MemLp id 2 μ) (hc : moment μ 1 = 0) :
    Tendsto (fun h : ℝ => (1 - Complex.normSq (charFun μ h)) / h^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (moment μ 2)) := by
  have hC : Continuous (fun h : ℝ => 1 + conj (charFun μ h)) := by fun_prop
  have hAt := (hC.tendsto 0).mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have h := (Complex.continuous_re.tendsto _).comp ((quadratic_defect hm hc).mul hAt)
  have hlimit : (((moment μ 2 : ℂ) / 2) * (1 + conj (charFun μ 0))).re = moment μ 2 := by
    rw [charFun_zero]
    simp
    ring
  rw [hlimit] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change (((1 - charFun μ s) / (s : ℂ)^2) * (1 + conj (charFun μ s))).re =
    (1 - Complex.normSq (charFun μ s)) / s^2
  rw [div_mul_eq_mul_div]
  simp [div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.normSq_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring_nf
  simp

private theorem mixed_quotient (hm : MemLp id 2 μ) (hc : moment μ 1 = 0) (t : ℝ) :
    Tendsto (fun h : ℝ =>
      (charFun μ (t + h / 2) - charFun μ (t - h / 2) * charFun μ h) / (h : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (charFun μ) t)) := by
  have hd : Differentiable ℝ (charFun μ) := (contDiff_charFun (n := 2) hm).differentiable (by simp)
  have hp : HasDerivAt (fun h : ℝ => t + h / 2) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add t
  have hn : HasDerivAt (fun h : ℝ => t - h / 2) (-(1 / 2)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub t
  have ht₁ := (hd (t + 0 / 2)).hasDerivAt.scomp 0 hp
  have ht₂ := (hd (t - 0 / 2)).hasDerivAt.scomp 0 hn
  have hcenter := (hd 0).hasDerivAt
  rw [centered_first_derivative hm hc] at hcenter
  have h0 : charFun μ 0 = 1 := by simp [charFun_zero]
  have hx := ht₁.sub (ht₂.mul hcenter)
  have hx' : HasDerivAt (fun h : ℝ =>
      charFun μ (t + h / 2) - charFun μ (t - h / 2) * charFun μ h)
      (deriv (charFun μ) t) 0 := by
    convert hx using 1 <;> try rfl
    simp [h0, Complex.real_smul]
    ring
  simpa [h0, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul] using hx'.tendsto_slope_zero

/-- The exact two-sided coalescence limit for a centered law with finite second moment. -/
theorem tendsto_threePointDeterminant (hm : MemLp id 2 μ) (hc : moment μ 1 = 0) (t : ℝ) :
    Tendsto (fun h : ℝ => threePointDeterminant μ t h / (h : ℂ)^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (coalescenceCurvature μ t : ℂ)) := by
  have ha : Continuous (fun h : ℝ => 1 - Complex.normSq (charFun μ (t - h / 2))) := by
    simp only [Complex.normSq_apply]
    fun_prop
  have hat : Tendsto (fun h : ℝ => 1 - Complex.normSq (charFun μ (t - h / 2)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 - Complex.normSq (charFun μ t))) := by
    simpa using (ha.tendsto 0).mono_left nhdsWithin_le_nhds
  have hn := (Complex.continuous_normSq.tendsto _).comp (mixed_quotient hm hc t)
  have hp := ((hat.mul (power_defect hm hc)).sub hn)
  rw [mul_comm (1 - Complex.normSq (charFun μ t))] at hp
  have h := (Complex.continuous_ofReal.tendsto _).comp hp
  unfold coalescenceCurvature power
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change (((1 - Complex.normSq (charFun μ (t - s / 2))) *
      ((1 - Complex.normSq (charFun μ s)) / s^2) -
      Complex.normSq ((charFun μ (t + s / 2) -
        charFun μ (t - s / 2) * charFun μ s) / (s : ℂ)) : ℝ) : ℂ) =
      threePointDeterminant μ t s / (s : ℂ)^2
  rw [three_point_factorization, Complex.normSq_div]
  simp [Complex.normSq_ofReal, sub_div, mul_div_assoc, pow_two]

end

end

end D5.S3.Analytic.MomentMinors.SpectralCoalescence
