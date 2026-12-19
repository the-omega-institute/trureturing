# The isolated equal-weight phase face has a strict relaxation gap

## Abstract

The isolated equal-weight phase face has a strict relaxation gap

**Theorem 1.1 (Four balanced unit phases split into opposite pairs).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.opposite_pairs`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.opposite_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero pair sum fixes the product from that sum and its conjugate, so the two opposite pair sums have equal pair products. Zero pair sum is handled separately.

**Theorem 1.2 (The coherent minimum is two over forty-nine, and the relaxed minimum is zero).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.exact_relaxation_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.exact_relaxation_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Opposite-pair cancellation reduces the coherent lower bound to three reverse-triangle estimates. A two-coordinate complex factor has four unit columns, zero sum, a nonzero first minor and zero objective. The constraints describe the isolated equal-weight phase face.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.exact_relaxation_gap`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.opposite_pairs`
