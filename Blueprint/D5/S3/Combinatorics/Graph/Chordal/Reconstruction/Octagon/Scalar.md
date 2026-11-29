# Pinned scalar reconstruction

## Abstract

A scalar potential with unit residual and prescribed zero values on an old clique.

**Theorem 1.1 (Shortest walks from the old clique).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Scalar.exists_pinned_scalar_fit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Scalar.exists_pinned_scalar_fit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give each directed edge cost one plus its scalar gain. Unit triangle curl bounds the gain around a chordal cycle by its length minus two. Closing a path between old vertices with their old edge shows that every walk between old vertices has nonnegative cost. The infimum of costs from the old clique is zero there and satisfies both directed edge inequalities. Components disjoint from the old clique use the scalar chordal fit.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Scalar.exists_pinned_scalar_fit`
