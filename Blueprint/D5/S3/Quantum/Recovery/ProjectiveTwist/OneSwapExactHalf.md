# The exact-half one-swap polynomial exclusion

## Abstract

The exact-half one-swap polynomial exclusion

**Theorem 1.1 (The residual exact-half equations have no common physical-range root).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.no_exact_half_common`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.no_exact_half_common` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A literal Bezout combination eliminates the pivot coordinate. Its remaining real factor expands into two nonnegative squares and a positive constant, hence the two specified polynomials do not vanish together for s greater than one quarter. The physical gauge derivation of those polynomials and the complete one-swap assembly are written separately.

**Theorem 1.2 (The square discriminant coefficients force a nonzero factor relation).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.square_coefficient_forces_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.square_coefficient_forces_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compare the literal constant, linear, quadratic and quartic coefficients. Nonzero constant and residual terms exclude one sign of the squared comparison, leaving the required product relation.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.no_exact_half_common`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.square_coefficient_forces_factor`
