# Minimum-rank rational complete-positivity obstruction

## Abstract

RationalCPRankFour

This is the explicit order-thirty-two rational matrix R G R-transpose of rank four. Its nine real nonnegative Gram columns are exact. An arbitrary-width rational Gram is range-lifted into the actual facet cone, whose only rational exposed zero is zero. The prior rank-at-most-three theorem is a separate mathematical supplier.

**Theorem 1.1 (Rational range left inverse).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.left_identity`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.left_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual facet matrix has an explicit rational left inverse.

**Theorem 1.2 (Actual covariance recovered by range lifting).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.gram_from_witness`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.gram_from_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applying the rational left inverse on both sides recovers the original four-dimensional covariance.

**Theorem 1.3 (Literal witness rank is four).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.witness_rank`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.witness_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact rank of the actual rational matrix is four.

**Theorem 1.4 (Actual atoms belong to the rational facet cone).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.atom_in_cone`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.atom_in_cone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each atom is a positive combination of its two rational neighboring generators.

**Theorem 1.5 (Exact real nine-column Gram).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.actual_real_factor`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.actual_real_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual matrix is the Gram of its displayed real nonnegative columns.

**Theorem 1.6 (Entrywise nonnegative actual real factor).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.realB_nonnegative`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.realB_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every entry of the nine-column Gram factor is nonnegative.

**Theorem 1.7 (Arbitrary finite rational Gram range).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.factor_range`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.factor_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any rational Gram with the actual witness lies in the rational facet-matrix range.

**Theorem 1.8 (No rational nonnegative Gram at any finite width).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.no_rational_gram`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.no_rational_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational exposed-zero obstruction rules out every finite rational nonnegative factorization of the actual witness.

**Theorem 1.9 (Literal witness has only positive entries).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.witness_entrywise_positive`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.witness_entrywise_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All entries of the actual rational matrix are strictly positive.

**Theorem 1.10 (Literal real witness rank is four).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.witness_real_rank`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.witness_real_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same actual matrix over the reals has rank exactly four.

**Theorem 1.11 (Actual real positive semidefinite matrix).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.witness_posSemidef`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.witness_posSemidef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected matrix PosSemidef predicate holds by the explicit real Gram.

**Theorem 1.12 (Actual completely positive Gram existence).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.actual_real_cp`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.actual_real_cp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonnegative nine-column real factor exists for the literal witness.

**Theorem 1.13 (Arbitrary finite rational factorization impossible).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.actual_no_rational_factor`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.actual_no_rational_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No finite number of rational nonnegative columns gives the literal witness.

**Theorem 1.14 (Positive integer rank-four complete-positivity obstruction).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFour.rank_four_integer_counterexample`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFour.rank_four_integer_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An actual strictly positive integer matrix has rational and real rank four and a real nonnegative Gram, but no finite rational nonnegative Gram of any width.

## References

- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.actual_no_rational_factor`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.actual_real_cp`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.actual_real_factor`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.atom_in_cone`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.factor_range`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.gram_from_witness`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.left_identity`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.no_rational_gram`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.rank_four_integer_counterexample`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.realB_nonnegative`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.witness_entrywise_positive`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.witness_posSemidef`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.witness_rank`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFour.witness_real_rank`
- Dependency: [D5/S3/LinearAlgebra/RationalCPRankFourExposure](RationalCPRankFourExposure.md)
