# The octagon projection constant

## Abstract

The four unsigned facets give an isometric embedding of the octagon plane in the four-dimensional supremum norm space.

**Theorem 1.1 (Least left-inverse norm).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Projection.octagon_projection_constant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Projection.octagon_projection_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The frame synthesis is a linear left inverse of norm at most (1 + √2)/2.

For any left inverse, the sum of its column vectors paired with the corresponding normals is the trace of the identity, namely two. Applying the left inverse to the four sign rows of the normal Gram matrix and summing their corresponding facet evaluations gives 2(1 + √2). Each sign row has supremum norm at most one, so the sum is bounded by four times the operator norm.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Projection.octagon_projection_constant`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane](Plane.md)
