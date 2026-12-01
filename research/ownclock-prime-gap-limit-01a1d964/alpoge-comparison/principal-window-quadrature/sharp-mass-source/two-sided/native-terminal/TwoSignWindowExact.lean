import D5.S3.Weil.Mertens.IntegratedExplicit.PrimeWindowPoleGrowth

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter MeasureTheory Set
open scoped Topology Interval
open D5.S3.Weil.Mertens.IntegratedExplicit.PrimeWindowPoleGrowth
open D5.S3.Weil.Mertens.IntegratedExplicit.PrimeOnlyTailCorrection (primeTail)
open D5.S3.Arith.Robin.CompleteMertensPeak (Q psiErrorKernel)

example {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hβ : 1 / 2 < ρ.re)
    {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      Y ^ (b * (ρ.re - 1 / 2) - ε) ≤
        (∫ x in Y..Y ^ b, max (-(∫ t in Ioi x, (Chebyshev.psi t - t) / t ^ 2)) 0 /
          Real.sqrt x) ∧
      Y ^ (b * (ρ.re - 1 / 2) - ε) ≤
        (∫ x in Y..Y ^ b, max (∫ t in Ioi x, (Chebyshev.psi t - t) / t ^ 2) 0 /
          Real.sqrt x) := by
  filter_upwards [off_line_zero_forces_signed_complete_window_mass hρ hβ hb hε] with Y hY
  exact ⟨by simpa only [one_mul, Q, psiErrorKernel] using hY 1 (Or.inl rfl),
    by simpa only [neg_one_mul, neg_neg, Q, psiErrorKernel] using hY (-1) (Or.inr rfl)⟩

example : ∀ {z₀ : ℂ}, riemannZeta z₀ = 0 → 1/2 < z₀.re →
    ∀ {b ε : ℝ}, 1 < b → 0 < ε →
    ∀ᶠ Y : ℝ in atTop, Y^(b*(z₀.re-1/2)-ε) ≤
      ∫ x in Y..Y^b, max (-primeTail x) 0 / Real.sqrt x :=
  @off_line_zero_forces_window_mass

example {b : ℝ} (hb : 1 < b) :
    RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ᶠ Y : ℝ in atTop,
      (∫ x in Y..Y^b, max (-primeTail x) 0 / Real.sqrt x) ≤ Y^η :=
  rh_iff_frequently_small_prime_windows hb

#print axioms off_line_zero_forces_signed_complete_window_mass
#print axioms off_line_zero_forces_window_mass
#print axioms rh_iff_frequently_small_prime_windows
