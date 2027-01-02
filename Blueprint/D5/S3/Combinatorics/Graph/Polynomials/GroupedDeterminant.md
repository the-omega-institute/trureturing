# Grouped diagonal determinants

## Abstract

Grouped diagonal coefficients select principal minors and preserve upper-half-plane nonvanishing.

**Theorem 1.1 (Coefficients select surviving principal minors).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant.grouped_diag_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant.grouped_diag_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the determinant expansion, a chosen diagonal variable deletes its row and column. If several diagonal entries share a variable, its exponent counts the deleted indices of that block. The coefficient is the sum of the principal determinants indexed by all survivor sets satisfying the prescribed counts.

**Theorem 1.2 (Nonvanishing after grouped coefficient extraction).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant.blockSlice_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant.blockSlice_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive imaginary diagonal makes a Hermitian matrix invertible by testing a putative kernel vector against its conjugate. Freezing the other variables leaves a univariate polynomial in the current block variable. Its leading coefficient is the previous slice with that block deleted. The Gauss–Lucas theorem then controls derivatives up to the exact degree, so extracting a coefficient preserves nonvanishing at the shifted evaluation point.

**Theorem 1.3 (Closure under pointwise evaluation limits).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant.limit_real_rooted_of_eval_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant.limit_real_rooted_of_eval_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a monic polynomial with only real roots, the norm of its value at a complex point is at least the absolute imaginary part raised to the degree. A sequence of fixed degree gives the same lower bound at the limit of the evaluations.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant.blockSlice_ne_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant.grouped_diag_coeff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant.limit_real_rooted_of_eval_tendsto`
