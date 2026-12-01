import D5.S3.Analytic.Laplace.TwoHarmonicBoundaryBudget

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
open D5.S3.Analytic.Laplace.TwoHarmonicBoundaryBudget

example {μ : Measure ℝ} {γ : ℝ} {z₀ z₁ : ℂ}
    (hc : ∀ σ : ℝ, 0 < σ → Integrable (fun y : ℝ => Real.exp (-σ * y)) μ)
    (h₀ : Tendsto (fun σ : ℝ => (σ : ℂ) * complexMGF id μ (-(σ : ℂ)))
      (𝓝[>] 0) (𝓝 z₀))
    (h₁ : Tendsto (fun σ : ℝ => (σ : ℂ) *
      complexMGF id μ (-((σ : ℂ) + (γ : ℂ) * Complex.I))) (𝓝[>] 0) (𝓝 z₁))
    (h₂ : Tendsto (fun σ : ℝ => (σ : ℂ) *
      complexMGF id μ (-((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I))) (𝓝[>] 0) (𝓝 0)) :
    Real.sqrt 2 * ‖z₁‖ ≤ z₀.re := by
  have bound := two_harmonic_boundary_budget hc h₀ h₁ h₂
  have radicand : 8 * ‖z₁‖ ^ 2 = 2 * (2 * ‖z₁‖) ^ 2 := by ring
  rw [norm_zero, zero_pow (by decide), zero_add, sub_zero, radicand,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq (show 0 ≤ 2 * ‖z₁‖ by positivity)] at bound
  linarith only [bound]

#print axioms two_harmonic_boundary_budget
