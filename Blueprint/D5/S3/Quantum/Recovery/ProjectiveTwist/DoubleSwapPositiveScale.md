# Positive reconstruction for the fixed-signal double swap

## Abstract

Positive reconstruction for the fixed-signal double swap

**Theorem 1.1 (A quartic root lifts exactly when both signed deficits are positive).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPositiveScale.chart_unequal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPositiveScale.chart_unequal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This consumes the actual squared-overlap deficit in the fixed-signal double-swap chart. The two tests do not divide by a signed overlap difference. The result reconstructs scalar intensities, not a twist or stationary tester.

**Theorem 1.2 (The equal-overlap branch has an exact positive filter).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPositiveScale.chart_equal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPositiveScale.chart_equal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum and difference of the intensities reconstruct the pair once the surviving quadratic root satisfies its sharp inequality. The two orderings coalesce at the equality boundary.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPositiveScale.chart_equal`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPositiveScale.chart_unequal`
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale](DoubleSwapScale.md)
