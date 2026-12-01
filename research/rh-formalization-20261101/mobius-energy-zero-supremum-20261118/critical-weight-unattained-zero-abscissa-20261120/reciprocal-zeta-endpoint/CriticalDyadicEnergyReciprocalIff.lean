import D5.S3.Arith.Robin.ForwardKernel.KappaGap
import D5.S3.Weil.ZetaPntBounds.MobiusDyadicBoundary
import D5.S3.Weil.ZetaPntBounds.ReciprocalZetaBoundaryZero
import D5.S3.Weil.ZetaPntBounds.ReciprocalZetaCriticalDyadicEnergy

/-! Critical signed dyadic Möbius energy and weighted reciprocal zeta mass
at the actual supremum of the real parts of nontrivial zeros. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace D5.S3.Weil.ZetaPntBounds.CriticalDyadicEnergyReciprocalIff

open D5.S3.Arith.Robin.ForwardKernel.KappaGap (zeroAbscissa zero_re_le_abscissa)
open D5.S3.Weil.Mertens.MobiusDyadicEnergy (mobiusDyadicDifference)
open D5.S3.Weil.ZetaPntBounds.MobiusDyadicBoundary
  (weighted_reciprocal_zeta_sq_bound_of_mobiusDyadicEnergy_of_lt_one)
open D5.S3.Weil.ZetaPntBounds.MobiusPartialSumL2Divergence (exists_nontrivial_zero_re_ge_half)
open D5.S3.Weil.ZetaPntBounds.ReciprocalZetaBoundaryZero
  (riemannZeta_ne_zero_of_integrable_weighted_reciprocal_sq)
open D5.S3.Weil.ZetaPntBounds.ReciprocalZetaCriticalDyadicEnergy
  (critical_weightedEnergy_of_weighted_reciprocal_zeta_sq)

/-- At the zero abscissa below one, finiteness of the critical signed dyadic
energy is equivalent to finiteness of the weighted squared reciprocal. -/
theorem critical_dyadic_energy_iff_weighted_reciprocal_zeta_sq
    (hΘ : zeroAbscissa < 1) :
    IntegrableOn
      (fun x : ℝ => mobiusDyadicDifference x ^ 2 * x ^ (-(2 * zeroAbscissa - 1))) (Ioi 1) ↔
      Integrable (fun y : ℝ =>
        1 / ((1 + |y|) ^ 2 * ‖riemannZeta
          ((zeroAbscissa : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)) := by
  obtain ⟨ρ, hρ, hρhalf⟩ := exists_nontrivial_zero_re_ge_half
  have hhalf : (1 / 2 : ℝ) ≤ zeroAbscissa := hρhalf.trans (zero_re_le_abscissa hρ)
  constructor
  · intro hE
    exact (weighted_reciprocal_zeta_sq_bound_of_mobiusDyadicEnergy_of_lt_one
      (by linarith only [hhalf]) hΘ hE).1
  · intro hMass
    have hLine := riemannZeta_ne_zero_of_integrable_weighted_reciprocal_sq hΘ hMass
    have hClosed (s : ℂ) (hs : zeroAbscissa ≤ s.re) (_hsOne : s ≠ 1) :
        riemannZeta s ≠ 0 := by
      rcases eq_or_lt_of_le hs with heq | hlt
      · have hpoint : ((zeroAbscissa : ℂ) + (s.im : ℂ) * Complex.I) = s := by
          rw [heq, Complex.re_add_im]
        simpa only [hpoint] using hLine s.im
      · intro hz
        have hs₀ : 0 < s.re := by linarith only [hhalf, hlt]
        have hs₁ : s.re < 1 := by
          by_contra! hone
          exact (riemannZeta_ne_zero_of_one_le_re hone) hz
        exact (not_lt_of_ge (zero_re_le_abscissa ⟨hz, hs₀, hs₁⟩)) hlt
    exact (critical_weightedEnergy_of_weighted_reciprocal_zeta_sq hhalf hΘ hClosed hMass).2

end D5.S3.Weil.ZetaPntBounds.CriticalDyadicEnergyReciprocalIff
