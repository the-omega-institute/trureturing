# Verification budgets for positive proof certificates

## Abstract

Resource bounds for submissions to the original typed SK verifier.

**Theorem 1.1 (Least common bounds for a certificate width).**

Lean statement: `D5/S0/Computability/WordNetwork/TypedSKProofWireBounds.wire_bounds_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/TypedSKProofWireBounds.wire_bounds_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the caller's ordered context, the declared type and the wire width. Decode the unsigned values in that width with the original positive certificate decoder. For the decoded submissions, take the largest first-return budget and the largest complete terminal tape size, each in its own coordinate. An empty class has both bounds zero.

**Theorem 1.2 (Larger widths admit the earlier class).**

Lean statement: `D5/S0/Computability/WordNetwork/TypedSKProofWireBounds.wire_width_mono`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/TypedSKProofWireBounds.wire_width_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same context and declared type, increasing the input width cannot decrease either common bound.

**Theorem 1.3 (One budget for both original runners).**

Lean statement: `D5/S0/Computability/WordNetwork/TypedSKProofWireBounds.decoded_terminal`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/TypedSKProofWireBounds.decoded_terminal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the common budget, the original instruction table and circuit return the same terminal tape. The tape reads back the actual verifier verdict, including a rejected submission when applicable. The terminal tape also occurs at the last continuing boundary, so its size is the peak explicit size of that particular run. The two class bounds may come from different submissions.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/TypedSKProofWireBounds.decoded_terminal`
- Truth anchor: `D5/S0/Computability/WordNetwork/TypedSKProofWireBounds.wire_bounds_iff`
- Truth anchor: `D5/S0/Computability/WordNetwork/TypedSKProofWireBounds.wire_width_mono`
- Dependency: [D5/S0/Computability/WordNetwork/ResourceBounds](ResourceBounds.md)
- Dependency: [D5/S0/Rewriting/TypedSKProofWire](../../Rewriting/TypedSKProofWire.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence](../../../S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.md)
