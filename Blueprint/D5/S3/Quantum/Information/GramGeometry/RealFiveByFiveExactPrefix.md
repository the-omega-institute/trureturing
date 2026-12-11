# The exact five-by-five real Gram prefix bound

## Abstract

The leading five eigenvalues of a real product-capped Gram sum to at most nineteen.

**Theorem 1.1 (Sharp leading-five bound and equality profile).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveExactPrefix.raw_product_bounded_five_by_five_prefix_le_nineteen`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveExactPrefix.raw_product_bounded_five_by_five_prefix_le_nineteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let B be a real positive semidefinite Gram matrix on five-by-five tensors. Assume its quadratic form on each product of two real vectors is bounded by the product of their squared Euclidean norms. Its first five eigenvalues in decreasing order sum to at most nineteen. The inequality is strict when the first eigenvalue is below four. Equality holds exactly when the five values are five, four, four, four, and two, in that order.

For the middle interval, the existing fifth-eigenvalue bound reduces any candidate at or above nineteen to a small four-mode defect. Projecting the averaged contraction onto a plane at the odd zero controls the skew singular values. The skew polar trace bound then forces the fifth eigenvalue below three. The existing guarded equality theorem supplies the equality profile.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveExactPrefix.raw_product_bounded_five_by_five_prefix_le_nineteen`
- Dependency: [D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveGuardedEquality](RealFiveByFiveGuardedEquality.md)
