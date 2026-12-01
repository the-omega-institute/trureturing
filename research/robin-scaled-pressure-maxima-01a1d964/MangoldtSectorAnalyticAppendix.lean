-- Insert in the sector envelope namespace with SignedMoments imported.

private theorem real_exponential_integrable {U : ℝ → ℝ} {θ C b : ℝ}
    (hU : Measurable U) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hbound : ∀ t : ℝ, 0 < t → |U t| ≤ C * (1 + t ^ θ)) :
    IntegrableOn (fun t : ℝ => U t * Real.exp (-b * t)) (Ici 0) := by
  apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
  have h₀ := rpow_exp_integrable (p := 0) (by norm_num) hb
  have hθi := rpow_exp_integrable (p := θ) (by linarith) hb
  refine ((h₀.add hθi).const_mul C).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Pi.add_apply,
    Real.rpow_zero, one_mul]
  calc
    |U t| * Real.exp (-b * t) ≤ (C * (1 + t ^ θ)) * Real.exp (-b * t) :=
      mul_le_mul_of_nonneg_right (hbound t ht) (Real.exp_nonneg _)
    _ = _ := by ring

open D5.S3.Analytic.Laplace.SignedMoments (moment moment_integrable moment_hasDerivAt)

private theorem smoothing_eq_moments {U : ℝ → ℝ} {z : ℂ}
    (hU : Measurable U)
    (hconv : ∀ b : ℝ, 0 < b → IntegrableOn
      (fun t : ℝ => U t * Real.exp (-b * t)) (Ici 0))
    (hz : 0 < z⁻¹.re) :
    smoothing U z = z⁻¹ * (z⁻¹ * moment U 1 z⁻¹ - 2 * moment U 0 z⁻¹) := by
  let f₁ : ℝ → ℂ := fun t => (t : ℂ) * (U t : ℂ) * Complex.exp (-(z⁻¹ * t))
  let f₀ : ℝ → ℂ := fun t => (U t : ℂ) * Complex.exp (-(z⁻¹ * t))
  have hi₁ : IntegrableOn f₁ (Ioi 0) := by
    simpa only [f₁, pow_one, neg_mul] using
      (moment_integrable hU hconv hz 1).mono_set Ioi_subset_Ici_self
  have hi₀ : IntegrableOn f₀ (Ioi 0) := by
    simpa only [f₀, pow_zero, one_mul, neg_mul] using
      (moment_integrable hU hconv hz 0).mono_set Ioi_subset_Ici_self
  unfold smoothing
  congr 1
  calc
    _ = ∫ t in Ioi (0 : ℝ), z⁻¹ * f₁ t - 2 * f₀ t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp [f₁, f₀]
      ring
    _ = z⁻¹ * moment U 1 z⁻¹ - 2 * moment U 0 z⁻¹ := by
      rw [integral_sub (hi₁.const_mul _) (hi₀.const_mul _), integral_const_mul,
        integral_const_mul]
      simp only [moment, integral_Ici_eq_integral_Ioi, pow_zero, pow_one, one_mul,
        f₁, f₀, neg_mul]

theorem smoothing_analyticOnNhd {U : ℝ → ℝ} {θ C : ℝ}
    (hU : Measurable U) (hθ : 0 ≤ θ)
    (hbound : ∀ t : ℝ, 0 < t → |U t| ≤ C * (1 + t ^ θ)) :
    AnalyticOnNhd ℂ (smoothing U) {z : ℂ | 0 < z.re} := by
  let V : Set ℂ := {z : ℂ | 0 < z.re}
  have hV : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hconv (b : ℝ) (hb : 0 < b) : IntegrableOn
      (fun t : ℝ => U t * Real.exp (-b * t)) (Ici 0) :=
    real_exponential_integrable hU hθ hb hbound
  have hinv {z : ℂ} (hz : z ∈ V) : 0 < z⁻¹.re := by
    change 0 < z.re at hz
    have hne : z ≠ 0 := by intro he; simp [he] at hz
    rw [Complex.inv_re]
    exact div_pos hz (lt_of_le_of_ne (Complex.normSq_nonneg _) (by
      intro he
      exact hne (Complex.normSq_eq_zero.mp he.symm)))
  refine (Complex.analyticOnNhd_iff_differentiableOn hV).mpr ?_
  intro z hz
  have hzr : 0 < z.re := hz
  have hne : z ≠ 0 := by intro he; simp [he] at hzr
  have hzInv := (hasDerivAt_id z).inv hne
  have h₁ := (moment_hasDerivAt hU hconv (hinv hz) 1).comp z hzInv
  have h₀ := (moment_hasDerivAt hU hconv (hinv hz) 0).comp z hzInv
  have hderiv := hzInv.mul ((hzInv.mul h₁).sub (h₀.const_mul (2 : ℂ)))
  refine hderiv.differentiableAt.differentiableWithinAt.congr ?_ ?_
  · intro w hw
    exact smoothing_eq_moments hU hconv (hinv hw)
  · exact smoothing_eq_moments hU hconv (hinv hz)
