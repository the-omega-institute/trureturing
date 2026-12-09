# The isolated equal-weight phase face has a strict relaxation gap

## Abstract

The isolated equal-weight phase face has a strict relaxation gap

**Theorem 1.1 (Four balanced unit phases split into opposite pairs).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.opposite_pairs`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.opposite_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero pair sum fixes the product from that sum and its conjugate, so the two opposite pair sums have equal pair products. Zero pair sum is handled separately.

**Theorem 1.2 (Every coherent choice has objective at least two over forty-nine).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.coherent_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.coherent_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact opposite matching identities reduce the coherent objective to three reverse-triangle bounds. The best of the three gives the stated bound and the literal fourth-root tuple attains it.

**Theorem 1.3 (A literal two-dimensional Gram factor attains zero).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.relaxed_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.relaxed_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four literal columns are unit vectors, sum to zero, and the first minor is nonzero. The normalized sum-of-squares objective vanishes. The factor is a certificate on the isolated phase face; no physical recovery source or tester is claimed.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.coherent_lower`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.opposite_pairs`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.relaxed_certificate`
