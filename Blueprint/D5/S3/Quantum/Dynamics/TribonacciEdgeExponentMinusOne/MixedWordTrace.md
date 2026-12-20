# Tribonacci edge words at exponent minus one

## Abstract

The ordered matrix product of every finite mixed Tribonacci edge word excludes exponent minus one.

**Definition 1.1 (Ordered signed trace).**

Lean statement: `D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace.orderedTrace`

*Formalization.* `D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace.orderedTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

False denotes the matrix with rows (1, −1) and (0, θ). True denotes the matrix with rows (θ, 0) and (−1, 1). The product preserves the list order.

**Theorem 1.2 (No finite mixed word hits the requested trace).**

Lean statement: `D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace.mixed_word_trace_ne_exponent_minus_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace.mixed_word_trace_ne_exponent_minus_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inputs in Requests #2048 are the real cubic root in (1, 2) and a finite list with both letters present. The parameter satisfies θ³ = θ² + θ + 1. The matrix trace from the pinned octant Tribonacci experiment differs from 1/θ + θ^(n+1), where n is the list length.

Cyclic rotation preserves trace and reduces every mixed word to positive pairs of maximal runs. Short and long run counts are handled analytically. Four closed integer checks cover the intervening run counts; the cone comparison excludes finite equality even for a limiting corner at the threshold. No higher negative exponent or nonperiodic case is claimed.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace.mixed_word_trace_ne_exponent_minus_one`
- Truth anchor: `D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace.orderedTrace`
- Dependency: [D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Proof](Proof.md)
