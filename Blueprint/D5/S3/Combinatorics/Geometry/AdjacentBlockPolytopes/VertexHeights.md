# Vertices of adjacent block polytopes

## Abstract

Vertices are precisely single-coordinate lifts of height vertices.

**Theorem 1.1 (Directions at a height vertex).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexHeights.height_extreme_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexHeights.height_extreme_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

A height vector is a vertex exactly when it is feasible and every direction fixing the zero heights and the tight edge sums vanishes. Finite slack permits a step in both directions for any vector satisfying these equalities.

**Theorem 1.2 (Extreme points and block sums).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexHeights.extreme_scaled_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexHeights.extreme_scaled_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

In any nonnegative dilation, two positive coordinates in the same block admit a transfer in both directions. A vertex consequently has at most one positive coordinate per block. Placing each height in a chosen coordinate gives all vertices over the extreme heights.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexHeights.extreme_scaled_iff`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexHeights.height_extreme_iff`
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges](RetainedEdges.md)
