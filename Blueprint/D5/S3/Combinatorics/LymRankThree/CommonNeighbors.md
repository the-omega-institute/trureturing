# Ordered triangles from common neighbors

## Abstract

A common-neighbor lower bound on the number of ordered triangles in a finite graph.

**Theorem 1.1 (Triangle count lower bound).**

Lean statement: `D5/S3/Combinatorics/LymRankThree/CommonNeighbors.orderedTriangleCount_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/LymRankThree/CommonNeighbors.orderedTriangleCount_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite simple graph, let m be its vertex count, D its ordered edge count and U its ordered triangle count. With real arithmetic the bound is 2D² − m²D ≤ mU. An edge contributes twice to D and a triangle contributes six times to U.

For every ordered edge (u,v), inclusion-exclusion bounds its common-neighbor count below by deg(u) + deg(v) − m. Summing and applying Cauchy–Schwarz to the degree sequence gives the bound. The inequality also holds for the empty graph.

## References

- Truth anchor: `D5/S3/Combinatorics/LymRankThree/CommonNeighbors.orderedTriangleCount_lower_bound`
