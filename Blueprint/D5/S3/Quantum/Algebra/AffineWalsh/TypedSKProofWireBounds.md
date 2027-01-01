# Verification budgets for positive proof certificates

## Abstract

Resource bounds for submissions to the original typed SK verifier.

**Theorem 1.1 (Least common bounds for a certificate width).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKProofWireBounds.wire_bounds_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKProofWireBounds.wire_bounds_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the caller's ordered context, the declared type and the wire width. Decode the unsigned values in that width with the original positive certificate decoder. For the decoded submissions, take the largest first-return budget and the largest complete terminal tape size, each in its own coordinate. An empty class has both bounds zero.

**Theorem 1.2 (Larger widths admit the earlier class).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKProofWireBounds.wire_width_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKProofWireBounds.wire_width_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same context and declared type, increasing the input width cannot decrease either common bound.

**Theorem 1.3 (One budget for both original runners).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKProofWireBounds.decoded_terminal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKProofWireBounds.decoded_terminal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a code that fits the fixed width and that the original certificate decoder reads as a subject and evidence. At the common budget, the original instruction table and circuit both halt with a true halt bit and the same complete tape. Reading that tape yields the actual verifier verdict, which can be a rejection. The first return budget is the number of continuing steps plus one. The last continuing boundary already has the complete terminal tape. Every continuing prefix uses at most that many steps and no more explicit cells than the terminal tape. The terminal tape size is at most the common cell bound. The common budget and cell bound can come from different submissions.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKProofWireBounds.decoded_terminal`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKProofWireBounds.wire_bounds_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKProofWireBounds.wire_width_mono`
- Dependency: [D5/S0/Computability/WordNetwork/ResourceBounds](../../../../S0/Computability/WordNetwork/ResourceBounds.md)
- Dependency: [D5/S0/Rewriting/TypedSKProofWire](../../../../S0/Rewriting/TypedSKProofWire.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence](TypedSKSixStateEquivalence.md)
