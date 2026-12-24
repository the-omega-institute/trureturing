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

**Definition 1.3 (Four vectors depending on a slope).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.plusSpinor`

*Formalization.* `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.plusSpinor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real slope t the four vectors of ℂ² are (1, 0), (t/3, (t/3)(1 + i)), (t/3, −t/6 − 1/2 + (−t/6 + 1/2)i) and (t/3, −t/6 + 1/2 + (−t/6 − 1/2)i).

**Definition 1.4 (Standard Hermitian form in two coordinates).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.innerTwo`

*Formalization.* `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.innerTwo` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The form is conjugate-linear in its first argument: the sum over the two coordinates of the conjugate of u times v.

**Theorem 1.5 (Unit length at the tetrahedral slope).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.spinors_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.spinors_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If t² = 3, each of the four vectors has length one. At t = 0 the second vector is zero, so the condition on the slope is needed.

**Theorem 1.6 (Equal overlaps at the tetrahedral slope).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.spinors_cross`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.spinors_cross` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If t² = 3, any two distinct vectors among the four have squared overlap 1/3. Hence their Bloch vectors are the vertices of a regular tetrahedron.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.gaussian_density_error_upper`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.innerTwo`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.plusSpinor`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.real_density_error_upper`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.spinors_cross`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.spinors_unit`
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading](../DensityReading.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification](../Realification.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance](RationalDistance.md)
