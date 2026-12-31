# Literal rank-four quadratic-field and facet certificates

## Abstract

RationalCPRankFourData

The actual nine quadratic-field atoms, positive weights, rational four-dimensional Gram, eighteen rational generators, and thirty-two facet rows are exact. Every adjacent-facet coordinate identity and the required sign comparison is checked with kernel reduction.

**Theorem 1.1 (Positive adjacent facet reader).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourData.facet_positive_read`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourData.facet_positive_read` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every selected neighboring facet is strictly positive on its associated triangle generator.

**Theorem 1.2 (Strictly interior rational origin).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourData.origin_strict`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourData.origin_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of the eighteen actual generators strictly satisfies every one of the thirty-two facet inequalities.

**Theorem 1.3 (Actual generator facet compatibility).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourData.ray_nonnegative_read`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourData.ray_nonnegative_read` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every generator satisfies every actual facet inequality.

**Theorem 1.4 (Exact facet coordinate readers).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourData.facet_coordinate_identity`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourData.facet_coordinate_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three selected adjacent readers plus the normal-complement vector reconstruct all four coordinate directions at each facet.

**Theorem 1.5 (Rational first-facet inverse).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourData.left_inverse_eq`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourData.left_inverse_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected four facet rows have an explicit rational left inverse.

**Theorem 1.6 (Rational covariance inverse).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourData.gram_inverse_eq`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourData.gram_inverse_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal four-dimensional rational covariance is invertible.

**Theorem 1.7 (Nine actual isotropic atoms).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourData.atom_zeroR`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourData.atom_zeroR` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every listed quadratic-field atom is an actual zero of the split quadratic form.

**Theorem 1.8 (Conjugate-plane tangency).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourData.atom_contactR`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourData.atom_contactR` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual conjugate companion is orthogonal for the polarized form.

**Theorem 1.9 (Nondegenerate local contact plane).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourData.conjug_positiveR`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourData.conjug_positiveR` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual conjugate atom has strictly positive quadratic value.

**Theorem 1.10 (Strict intergroup generator polarization).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourData.cross_positiveR`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourData.cross_positiveR` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every distinct group of rational generators has strictly positive cross polarization.

**Theorem 1.11 (Positive real quadratic-field weights).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourData.weight_positiveR`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourData.weight_positiveR` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All nine weights are strictly positive in the chosen embedding.

**Theorem 1.12 (Literal rational covariance Gram).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourData.gram_real_eq`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourData.gram_real_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All sixteen actual covariance entries equal the weighted quadratic-field Gram.

## References

- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourData.atom_contactR`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourData.atom_zeroR`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourData.conjug_positiveR`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourData.cross_positiveR`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourData.facet_coordinate_identity`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourData.facet_positive_read`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourData.gram_inverse_eq`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourData.gram_real_eq`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourData.left_inverse_eq`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourData.origin_strict`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourData.ray_nonnegative_read`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourData.weight_positiveR`
- Dependency: [D5/S3/LinearAlgebra/RationalCPOrderSixData](RationalCPOrderSixData.md)
