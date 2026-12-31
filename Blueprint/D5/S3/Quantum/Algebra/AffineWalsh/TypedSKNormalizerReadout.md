# Normalization on the six-state tape

## Abstract

The fixed six-state program returns the complete result of the bounded SK normalizer.

**Theorem 1.1 (Read the result at the common outer halt).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKNormalizerReadout.bounded_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKNormalizerReadout.bounded_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Load the fixed normalizer with any original bit string and source budget. The table and its circuit agree at every outer budget. They exhaust each budget before the first halt, then return the same terminal tape. Every actual halt of either controller decodes to the complete source result in the M1 frame, including an error when the source budget runs out.

**Theorem 1.2 (Recover the normal form of a typed term).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKNormalizerReadout.terminal_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKNormalizerReadout.terminal_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a typing judgment, the source reaches a unique well-typed normal form at a positive threshold, bounded by the shared loop budget for the stack run. The source has no result before that threshold. For every submitted source budget the outer run still halts. Its tape decodes to source exhaustion below the threshold, or to the affirmative decision and the entire encoded context and normal term at or above it.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKNormalizerReadout.bounded_readout`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKNormalizerReadout.terminal_readout`
- Dependency: [D5/S0/Rewriting/TypedSKExecutableAcceptance](../../../../S0/Rewriting/TypedSKExecutableAcceptance.md)
- Dependency: [D5/S0/Rewriting/TypedSKRunCode](../../../../S0/Rewriting/TypedSKRunCode.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal](BiTagSixStateUniversal.md)
