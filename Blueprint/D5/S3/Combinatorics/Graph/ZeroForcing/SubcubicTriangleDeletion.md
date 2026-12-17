# Connectivity-preserving triangle deletions

## Abstract

Triangle edge multiplicities control the number of edges that can be deleted with reachability preserved.

**Theorem 1.1 (At least three deletions per four triangles).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicTriangleDeletion.triangle_deletions`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicTriangleDeletion.triangle_deletions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let T be a finite family of triangles in a finite simple graph G. Suppose each nondiagonal edge is contained in at most two members of T. There is a spanning subgraph G′ with the same reachability relation and 4|E(G′)| + 3|T| ≤ 4|E(G)|. An edge contained in exactly one triangle removes that triangle. When every triangle edge is shared, take the three edges of one triangle. Their three partner triangles are distinct. Delete the first edge in the original triangle and the next two in the surviving partners, removing four triangles. Each deletion has an alternate two-edge path at the time it is made.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicTriangleDeletion.triangle_deletions`
