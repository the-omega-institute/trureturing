/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered and numerically certified return limits of the two signed zeta clocks. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnLimits
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.Depolarization

/-! The two physical measurements use the same primes, sampling rule, and height protocol. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns

open Filter
open HeightNormalization (count)
open LandauCoefficient (quadraticLandauCoefficient quadratic_landau_coefficient_interval)
open ReturnEnvelope (quadratic_coefficient_eq_marginals)
open SignedReturnLimits (signedPrimeClockReturns signed_protocol_ordered_limits)
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantBias (marginalBias)
open scoped Topology

/-- Sum of the six squared marginal biases with the four-level Bell normalization. -/
noncomputable def bellLimitCoefficient : ℝ :=
  ((marginalBias 2 3)^2 + (marginalBias 2 5)^2 + (marginalBias 2 6)^2 +
    (marginalBias 3 3)^2 + (marginalBias 3 5)^2 + (marginalBias 3 6)^2)/32

/-- Taking height before smoothing gives the sum of the six squared Bell
biases and zero for the twelve-ray return. -/
theorem signed_clock_return_limits :
    (∃ bell : ℕ → ℝ,
      (∀ M, Tendsto (fun H => ((count H : ℝ) / H)^2 * (signedPrimeClockReturns M H).1)
        atTop (𝓝 (bell M))) ∧
      Tendsto bell atTop (𝓝 bellLimitCoefficient)) ∧
    (∀ M, Tendsto (fun H => ((count H : ℝ) / H)^2 * (signedPrimeClockReturns M H).2)
      atTop (𝓝 0)) := by
  have coefficient : bellLimitCoefficient = quadraticLandauCoefficient :=
    quadratic_coefficient_eq_marginals
  simpa only [coefficient] using signed_protocol_ordered_limits

/-- A rational enclosure of the same six-bias limit in the signed-clock theorem. -/
theorem signed_clock_bell_limit_interval :
    0.00130358793732373 < bellLimitCoefficient ∧
      bellLimitCoefficient < 0.00130358793732374 := by
  have coefficient : bellLimitCoefficient = quadraticLandauCoefficient :=
    quadratic_coefficient_eq_marginals
  rw [coefficient]
  exact quadratic_landau_coefficient_interval

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns
