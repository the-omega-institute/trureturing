# Exact Gram residual, projection-index product bound and finite binomial turn comparison

## Abstract

Native Gram identities, exact normalized index comparison and elementary integer threshold. This records the scalar core for a separate written operational projection-index argument; it does not specify or reconstruct quantum channels.

**Theorem 1.1 (Exact Gram determinant residual).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.gram_residual`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.gram_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Writing A=sum h_i squared, B=sum m_i squared, C=sum h_i m_i, the sum of squares of B h_i minus C m_i equals B(AB-C squared).

**Theorem 1.2 (Dimension product bound).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.gram_product_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.gram_product_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The square of the dimension pairing is at most the product of the corresponding squared-norm sums.

**Theorem 1.3 (Exact proportionality criterion).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.gram_product_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.gram_product_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty finite support with positive m_i, this product bound is an equality exactly when all h_i equal a common scalar times m_i.

**Theorem 1.4 (Exact normalized defect composition).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.defect_compose`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.defect_compose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonzero real R and S, the normalized defect of RS equals that of R plus the defect of S weighted by the reciprocal of R.

**Theorem 1.5 (One-block product identity).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.one_block_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.one_block_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The square of a single dimensional product equals the product of the squared factors.

**Theorem 1.6 (Normalized product-index bound).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.normalized_index_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.normalized_index_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive h_i,m_i on nonempty support, the normalized loss determined by their squared pairing is bounded above by that determined by the product of their squared-norm sums.

**Theorem 1.7 (Exact normalized proportionality criterion).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.normalized_index_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.normalized_index_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive h_i,m_i on nonempty support, the two normalized losses are equal exactly when the vectors are proportional.

**Theorem 1.8 (One-block normalized identity).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.one_block_normalized`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.one_block_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a single block the normalized losses determined by the squared pairing and the product of squared factors coincide.

**Theorem 1.9 (Exact additive binomial turn criterion).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.binomial_ratio_turn`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.binomial_ratio_turn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural b at most N, the indicated neighboring product comparison holds exactly when 30b+13 is at most 17N.

**Theorem 1.10 (Exact subtraction binomial turn criterion).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.binomial_ratio_turn_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.binomial_ratio_turn_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive natural N and b at most N, the comparison is equivalent to 30b being at most 17N minus 13. Positivity of N is needed to avoid natural subtraction truncation.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.binomial_ratio_turn`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.binomial_ratio_turn_sub`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.defect_compose`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.gram_product_bound`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.gram_product_eq_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.gram_residual`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.normalized_index_bound`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.normalized_index_eq_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.one_block_normalized`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.one_block_product`
