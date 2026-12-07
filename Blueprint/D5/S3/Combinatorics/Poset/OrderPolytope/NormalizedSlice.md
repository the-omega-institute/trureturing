# Monotonicity of the normalized lower gap

## Abstract

The normalized lower and upper gaps vary monotonically along order slices.

**Theorem 1.1 (Monotonicity of the normalized lower gap).**

Lean statement: `D5/S3/Combinatorics/Poset/OrderPolytope/NormalizedSlice.lowerGapRatio_monotoneOn`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/OrderPolytope/NormalizedSlice.lowerGapRatio_monotoneOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On positive-mass slices with a marked value strictly between zero and one, the conditional mean gap to the predecessor maximum, divided by the marked value, is nondecreasing. Rescale by the marked value and apply the real slice truncation inequality. Order duality and coordinate reflection give the opposite monotonicity for the upper gap divided by one minus the marked value.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/OrderPolytope/NormalizedSlice.lowerGapRatio_monotoneOn`
- Dependency: [D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice](CubicalSlice.md)
