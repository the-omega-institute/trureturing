import Reg.D5.S3.Weil.Mertens.IntegratedExplicit.RobinWindowMass

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Real Set
open D5.S3.Arith.Robin.CompleteMertensPeak (psiErrorKernel)
open D5.S3.Weil.Mertens.WeightedTailTransport (tail weightedTail)
open D5.S3.Weil.Mertens.WeightedTailInverse (a v)
open D5.S3.Weil.Mertens.WeightedTailWindowMass
open D5.S3.Weil.Mertens.IntegratedExplicit.RobinWindowMass

example {k g : ℝ → ℝ} {Y X B c : ℝ}
    (hY : 2 ≤ Y) (hYX : Y ≤ X) (hXB : X ≤ B) (hk : IntegrableOn k (Ioi Y))
    (hg : IntegrableOn g (Icc Y B))
    (hg0 : ∀ t ∈ Icc Y B, 0 ≤ g t) (hgW : ∀ t ∈ Icc Y B, -weightedTail k t ≤ g t)
    (hc0 : 0 ≤ c) (hc : -(tail k B - a B * weightedTail k B) ≤ c) :
    (∫ x in Y..X, max (-tail k x) 0 / sqrt x) ≤
      (∫ t in Y..X, (a t / sqrt t) * g t) +
      (∫ t in Y..B, (2 * (sqrt (min t X) - sqrt Y) * v t) * g t) +
        2 * (sqrt X - sqrt Y) * c :=
  negative_mass_le_of_majorant hY hYX hXB hk hg hg0 hgW hc0 hc

example (Y b : ℝ) : robinBudget Y b =
    (∫ t in Y..Y ^ b, (a t / sqrt t) * max (-weightedTail psiErrorKernel t) 0) +
      sqrt Y * max (-(tail psiErrorKernel (Y ^ b) -
        a (Y ^ b) * weightedTail psiErrorKernel (Y ^ b))) 0 := rfl

example {z : ℂ} (hz : riemannZeta z = 0) (hβ : 1 / 2 < z.re) (hβ₁ : z.re < 1)
    {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      Y ^ (z.re - 1 / 2 - ε) ≤
        (∫ t in Y..Y ^ b, (a t / sqrt t) * max (-weightedTail psiErrorKernel t) 0) +
          sqrt Y * max (-(tail psiErrorKernel (Y ^ b) -
            a (Y ^ b) * weightedTail psiErrorKernel (Y ^ b))) 0 :=
  off_line_zero_forces_robin_budget hz hβ hβ₁ hb hε

example {b : ℝ} (hb : 1 < b)
    (h : ∀ η : ℝ, 0 < η → ∃ᶠ Y : ℝ in atTop,
      (∫ t in Y..Y ^ b, (a t / sqrt t) * max (-weightedTail psiErrorKernel t) 0) +
        sqrt Y * max (-(tail psiErrorKernel (Y ^ b) -
          a (Y ^ b) * weightedTail psiErrorKernel (Y ^ b))) 0 ≤ Y ^ η) :
    RiemannHypothesis :=
  rh_of_frequently_small_robin_windows hb h

#print axioms negative_mass_le_of_majorant
#print axioms negative_mass_le
#print axioms weightedNegativeMass_nonneg
#print axioms prime_mass_le
#print axioms prime_mass_le_power
#print axioms off_line_zero_forces_robin_budget
#print axioms rh_of_frequently_small_robin_windows
#print axioms Reg.D5.S3.Weil.Mertens.WeightedTailWindowMass.exactAudit
#print axioms Reg.D5.S3.Weil.Mertens.WeightedTailWindowMass.budgetAudit
#print axioms Reg.D5.S3.Weil.Mertens.IntegratedExplicit.RobinWindowMass.intervalAudit
#print axioms Reg.D5.S3.Weil.Mertens.IntegratedExplicit.RobinWindowMass.powerAudit
