# Actual fixed-excess mark inversion and inverse variance

## Abstract

Actual fixed-excess mark inversion and inverse variance

**Theorem 1.1 (Positive total coefficient persists under added through sites).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse.totalCoeff_pos_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse.totalCoeff_pos_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existing coefficient-positivity lemma is made public without changing its proof or statement. It keeps each intermediate mask in the feasible upper ideal used by the grouped inverse.

**Theorem 1.2 (Exact actual physical left inverse).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse.actual_left_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse.actual_left_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When every feasible through mask also has positive literal observed-support coefficient, the signed subset formula is a left inverse of the checked physical likelihood. Positivity of the actual zero-excess coefficient ensures all relevant inclusion intervals are present. The signs cancel by the exact alternating powerset identity.

**Theorem 1.3 (Exact physical inverse second moment).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse.actual_inverse_second_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse.actual_inverse_second_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each actual conditional through mask, the second moment of each signed inverse coordinate is an exact binomially weighted coefficient sum, and is zero outside inclusion. This is the finite input to full mask-law statistical risk; the empirical inverse risk and sharp many-sample exponent are separate written arguments, not kernel-checked by this statement.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse.actual_inverse_second_moment`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse.actual_left_inverse`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse.totalCoeff_pos_mono`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank](MarkObservationRank.md)
