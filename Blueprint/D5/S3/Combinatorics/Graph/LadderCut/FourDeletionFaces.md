# Auxiliary edges and neighborhood completions

## Abstract

Rungs and blocked-boundary diagonals determine how triangles enter the four-deletion cut complex of either physical ladder seam for n ≥ 5.

**Definition 1.1 (Auxiliary graph).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.fourDeletionAuxGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.fourDeletionAuxGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In physical rail coordinates, the ladder's rail edges preserve the rail label across every interior column boundary. The seam from column n − 1 to column 0 preserves the label for the circular ladder (t = 0) and exchanges it for the Möbius ladder (t = 1). The auxiliary graph joins opposite rails within a column and uses the complementary rail matching across each boundary.

**Theorem 1.2 (The auxiliary graph is connected).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.fourDeletionAuxGraph_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.fourDeletionAuxGraph_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each forward step the diagonal reaches the next column, and a rung allows either rail there.

**Theorem 1.3 (Triangles containing an auxiliary edge).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.triangle_face_of_auxEdge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.triangle_face_of_auxEdge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete the triangle to a full deleted column and a disjoint blocked boundary. If the triangle contains a rung, choose a boundary through its third vertex away from the rung column. Otherwise complete the third vertex's column to a rung, unless it is already an endpoint column and the triangle contains that rung.

**Theorem 1.4 (Neighborhood completion of an auxiliary-edge-free face).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.triangle_neighborhood_completion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.triangle_neighborhood_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a facet containing the triangle, every auxiliary edge meets the fourth vertex. The facet classification therefore gives two distinct blocked boundaries meeting at that vertex. The two other endpoints and the fourth vertex form the neighborhood of its surviving rung partner. Each of the other three triangles contains at least one of the two diagonals.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.fourDeletionAuxGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.fourDeletionAuxGraph_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.triangle_face_of_auxEdge`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.triangle_neighborhood_completion`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns](FourDeletionColumns.md)
