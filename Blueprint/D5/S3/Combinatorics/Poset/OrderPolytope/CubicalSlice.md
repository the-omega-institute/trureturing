# Correlation for real order slices

## Abstract

Cubical integration transfers finite correlation to real order slices.

**Theorem 1.1 (Correlation for real order slices).**

Lean statement: `D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice.integral_orderSlice_truncation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice.integral_orderSlice_truncation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lebesgue integration on an equal-volume cubical grid gives weighted sums over finite order slices. The grid indicators converge almost everywhere away from the coordinate and comparison boundaries. Dominated convergence transfers the finite truncation inequality to the real slice.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice.integral_orderSlice_truncation`
- Dependency: [D5/S3/Combinatorics/Poset/OrderPolytope/FiniteSliceCorrelation](FiniteSliceCorrelation.md)
