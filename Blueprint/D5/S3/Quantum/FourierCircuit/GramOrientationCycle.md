# The signed cross-determinant cycle is visible in the marginal Grams

## Abstract

The signed cross-determinant cycle is visible in the marginal Grams

**Theorem 1.1 (Three matched real sector Grams recover the signed product of cross determinants).**

Lean statement: `D5/S3/Quantum/FourierCircuit/GramOrientationCycle.cross_cycle_from_grams`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/GramOrientationCycle.cross_cycle_from_grams` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The adjugate of each actual input Gram is the outer product of its signed maximal-minor normal. Squaring one edge pairing gives a two-adjugate trace and loses its sign; multiplying all three pairings gives a three-adjugate trace that retains the signed cycle. This is a statement about the original matched columns and does not posit a fitted common output frame.

**Theorem 1.2 (Root-free marginal tests rule out a nonnegative cycle when all three directional gates require negative orientation).**

Lean statement: `D5/S3/Quantum/FourierCircuit/GramOrientationCycle.gram_only_directional_cycle_excluded`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/GramOrientationCycle.gram_only_directional_cycle_excluded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two-adjugate trace supplies the squared determinant in each directional threshold, including a negative threshold without squaring away its sign. If all three local gates must choose negative orientation but the three-adjugate trace is nonnegative, the three genuine cross tensors cannot pass simultaneously. The implication applies to the stated directional Bell inequalities; it does not make the common C3 chart universal or settle dimension-six mutually unbiased bases.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/GramOrientationCycle.cross_cycle_from_grams`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/GramOrientationCycle.gram_only_directional_cycle_excluded`
