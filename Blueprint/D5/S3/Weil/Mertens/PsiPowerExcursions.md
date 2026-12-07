# Signed Chebyshev power excursions from a zeta zero

## Abstract

A genuine zeta zero with real part larger than a positive exponent forces both signs of the Chebyshev psi error to exceed arbitrary multiples of that power along arbitrarily large cutoffs.

**Theorem 1.1 (Positive and negative power excursions).**

Lean statement: `D5/S3/Weil/Mertens/PsiPowerExcursions.psi_two_sided_power_excursions_of_off_line_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/PsiPowerExcursions.psi_two_sided_power_excursions_of_off_line_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a zero rho with 0 < sigma < Re rho < 1, a positive multiplier M, and any cutoff X, there are u,v > X with psi(u) − u > M times u to the power sigma and v − psi(v) > M times v to the power sigma. The proof applies a polar Laplace obstruction separately to the two signs, using a nonzero residue at the actual zero and regularity along the positive real axis.

## References

- Truth anchor: `D5/S3/Weil/Mertens/PsiPowerExcursions.psi_two_sided_power_excursions_of_off_line_zero`
- Dependency: [D5/S3/Analytic/Boundary/WeightedLogDerivativeResidue](../../Analytic/Boundary/WeightedLogDerivativeResidue.md)
- Dependency: [D5/S3/Weil/Mertens/ActualPsiTailEulerBridge](ActualPsiTailEulerBridge.md)
- Dependency: [D5/S3/Weil/Mertens/CriticalThetaTailPeak](CriticalThetaTailPeak.md)
- Dependency: [D5/S3/Zeros/GRH/Lib/Analytic/Landau/PolarLandau](../../Zeros/GRH/Lib/Analytic/Landau/PolarLandau.md)
