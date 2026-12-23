# The sharp bounded-field pair test for the two-cap count law

## Abstract

The sharp bounded-field pair test for the two-cap count law

**Theorem 1.1 (The pair covariance has an exact two-moment sign numerator).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.normalized_covariance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.normalized_covariance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With a nonzero normalization factor, this is the exact pair test in the exchangeable degree-two cap law.

**Theorem 1.2 (One mixture of the two endpoints optimizes the sign test over all finite weights).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.finite_box_pair_dominated`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.finite_box_pair_dominated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take nonnegative finite mixture weights summing to one, with fields in [l,h], 0 ≤ l < h, B,E ≥ 0 and D > 0. At fixed second moment minimize the mean, then clip a quadratic vertex to the squared field interval. This maximizes the sign numerator.

**Theorem 1.3 (The singleton-complement test also has one sharp endpoint optimizer).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.block_box_critical_test`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.block_box_critical_test` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 ≤ l < h, B ≥ 0 and E > 0, the block criterion tests the scalar sign. The score is linear in second moment at fixed mean and concave on the endpoint chord. An endpoint mixture attains the bound via a separate theorem.

**Theorem 1.4 (The endpoint optimizer lifts to an ordinary mixture of normalized field laws).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.reverse_endpoint_tilt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.reverse_endpoint_tilt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two positive normalizers explicitly give the original probability weight.

**Theorem 1.5 (Fixing the mean changes the location of the worst second moment).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.cap_three_interior_rational_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.cap_three_interior_rational_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A literal three-site rational witness has negative scores at both variance endpoints but positive score at the interior vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.block_box_critical_test`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.cap_three_interior_rational_witness`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.finite_box_pair_dominated`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.normalized_covariance`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.reverse_endpoint_tilt`
