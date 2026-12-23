# Uniform subdivision

## Abstract

Uniformly subdividing every edge scales old-vertex distances

**Definition 1.1 (Oriented edge presentations).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.EdgePresentation`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.EdgePresentation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An edge index has left and right endpoints that are adjacent, and every adjacency has a representative in at least one of the two orientations.

**Definition 1.2 (Subdivision vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Vertices are the old vertices together with d − 1 interior positions for each edge index.

**Definition 1.3 (Embedding old vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.old`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.old` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An old vertex occupies the left summand of the subdivision vertex type.

**Definition 1.4 (Oriented chain steps).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.Arc`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.Arc` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An arc goes from the left endpoint to the first interior position, between consecutive interior positions of the same edge, or from the last interior position to the right endpoint.

**Definition 1.5 (Subdivision graph).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subdivision adjacency is the symmetrization of the oriented chain steps.

**Theorem 1.6 (Scaled extended distance).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.subdivision_edist_old`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.subdivision_edist_old` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For d ≥ 2, extended distance between old vertices is multiplied by d. Lifting walks gives the upper bound. Interpolating scaled distance labels from both endpoints bounds how fast distance can change along each subdivided edge. Projecting reachability back to the original graph handles infinite distances.

**Theorem 1.7 (Connected subdivision).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For d ≥ 2, lifting core walks and joining each interior position to an endpoint preserves connectedness.

**Definition 1.8 (Ordered edges).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.OrderedEdge`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.OrderedEdge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An ordered edge is an edge represented by its unique increasing endpoint pair.

**Definition 1.9 (Canonical ordered presentation).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.orderedPresentation`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.orderedPresentation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

orderedPresentation supplies the canonical edge orientation on a linearly ordered vertex type.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.Arc`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.EdgePresentation`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.OrderedEdge`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.old`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.orderedPresentation`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.subdivision_edist_old`
