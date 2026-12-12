# Tetrahedral approximation at a fixed denominator budget

## Abstract

Tetrahedral approximation at a fixed denominator budget

**Theorem 1.1 (Quadratic upper bound with one Gaussian-rational child level).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.gaussian_density_error_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.gaussian_density_error_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every sufficiently large budget D, the Gaussian-rational model admits a positive semidefinite trace-one input with denominator at most D and total variation error at most C/D². The Gram matrix is affine in the slope t. Completing the square proves positivity for t² ≤ 3, and the normalized table at t = √3 is the tetrahedral target. The positive solutions of a² − 3b² = −2 give slopes a/b approaching √3 from below. The next b is less than four times the current b. Choosing the last b with 288b ≤ D and bounding the derivatives of the normalized entries gives the stated rate. [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1521)

**Theorem 1.2 (Quadratic upper bound with two real-rational child levels).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.real_density_error_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.real_density_error_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the Gaussian-rational bound at the integer budget ⌊D/2⌋. Trace-one realification preserves the normalized table and converts a common Gaussian denominator d to the integer denominator 2d. For D ≥ 3, D ≤ 3⌊D/2⌋, which supplies the real-rational error constant.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.gaussian_density_error_upper`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.real_density_error_upper`
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading](../DensityReading.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification](../Realification.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance](RationalDistance.md)
