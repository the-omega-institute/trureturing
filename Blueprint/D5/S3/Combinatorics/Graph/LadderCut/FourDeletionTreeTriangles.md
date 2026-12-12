# First-step triangles

## Abstract

A spanning tree of the auxiliary graph specifies triangles in the four-deletion cut complex.

**Theorem 1.1 (Order on physical vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionVertexRank_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionVertexRank_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The vertex rank is twice the column index plus the rail indicator, so it determines both coordinates.

**Definition 1.2 (Tree triangle subcomplex).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionTreeTriangleComplex`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionTreeTriangleComplex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Include every vertex and edge. For each edge outside the tree, order its endpoints by rank and include the triangle formed by those endpoints and the first tree-path step from the smaller endpoint.

**Theorem 1.3 (Inclusion in the cut complex).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionTreeTriangleComplex_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionTreeTriangleComplex_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tree step is an auxiliary edge and hence its triangle is a cut face. Every pair of vertices also extends to a triangle containing a rung.

**Theorem 1.4 (Spanning tree and unique triangle step).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.exists_fourDeletionTreeTriangleComplex`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.exists_fourDeletionTreeTriangleComplex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Connectivity supplies the spanning tree. A shortest walk in the tree is a path, and the tree has a unique path between its endpoints. The first step reduces the remaining distance by one.

**Theorem 1.5 (Number of ordered tree triangles).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionTreeTriangle_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionTreeTriangle_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected edge is the unique longest edge in its triangle. The unique first tree step gives one triangle for each edge outside the tree. Subtracting the 2n − 1 tree edges from the complete graph's edge count gives choose(2n − 1, 2).

**Definition 1.6 (Collapse to the spanning tree).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionTreeTriangleCollapse`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionTreeTriangleCollapse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Remove a remaining non-tree edge of greatest tree distance with its first-step triangle. In each indexed triangle the indexing edge is strictly longer than the other two edges. A different triangle containing the chosen edge would have a longer indexing edge, which has already been removed. Equal distances may be processed in either order. With no non-tree edges remaining, the complex is the spanning tree and the sequence has no further steps.

**Theorem 1.7 (Reduction of ordered edges).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionEdgeReduction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionEdgeReduction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the ordered integer chains, the boundary of the triangle removed at each step contains its free edge with coefficient plus or minus one. Subtracting the other two edge terms expresses the free edge in terms of retained edges modulo tree-triangle boundaries. Iterating expresses each cut-complex edge generator as a tree-supported chain modulo those boundaries.

**Theorem 1.8 (Filling by tree triangles).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionFilling`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionFilling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For either ladder and every spanning tree of its auxiliary graph, each ordered triangle chain has the same boundary as an integer combination of the tree triangles. Edge reduction expresses the boundary as a tree-triangle boundary plus a tree chain. The tree chain has zero boundary because the ordered boundary squares to zero. For each tree edge, summing the boundary over the component of its lower endpoint after deleting that edge gives the negative of its coefficient. Hence all the tree coefficients vanish.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.exists_fourDeletionTreeTriangleComplex`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionEdgeReduction`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionFilling`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionTreeTriangleCollapse`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionTreeTriangleComplex`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionTreeTriangleComplex_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionTreeTriangle_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.fourDeletionVertexRank_injective`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel](FourDeletionCokernel.md)
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces](FourDeletionFaces.md)
- Dependency: [D5/S3/Geometry/FiniteRelativeSimplicialCollapse](../../../Geometry/FiniteRelativeSimplicialCollapse.md)
