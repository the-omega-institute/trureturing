# A common n-point set for every n-vertex planar graph

## Abstract

For every natural n a finite set P of exactly n plane points exists such that every simple graph on Fin n admitting a strict straight-line planar drawing has an injective vertex placement in P and a drawing by at most one bend per edge. The two closed segments of each actual edge meet exactly at their bend, an edge path contains no unrelated vertex, and two distinct edge paths intersect only at images of common endpoints. The componentwise marked layouts and the uniform finite rank-spacing argument establish all quantifiers together.

**Theorem 1.1 (Combining separate block layouts).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/Universal.marked_of_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/Universal.marked_of_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

Suppose the vertices have finitely many block labels, each edge lies entirely in one block, and each block has a marked layout on its own vertices and edges. Choose a common width greater than every local rank and translate each block into an ordered disjoint interval. Edges in different blocks then satisfy the separation alternatives, and within-block inequalities are unchanged.

**Theorem 1.2 (Marked layouts of all planar graphs).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/Universal.marked_all_straight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/Universal.marked_all_straight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

Every finite simple graph that admits a strict straight-line planar drawing has a marked integer layout. Restrict the drawing to each connected component, choose its connected marked layout, and concatenate the components. This includes isolated vertices and the empty graph.

**Theorem 1.3 (A common n-point set for every n-vertex planar graph).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/Universal.exact_universal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/Universal.exact_universal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

For every natural n a finite set P of exactly n plane points exists such that every simple graph on Fin n admitting a strict straight-line planar drawing has an injective vertex placement in P and a drawing by at most one bend per edge. The two closed segments of each actual edge meet exactly at their bend, an edge path contains no unrelated vertex, and two distinct edge paths intersect only at images of common endpoints. The componentwise marked layouts and the uniform finite rank-spacing argument establish all quantifiers together.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/Universal.exact_universal`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/Universal.marked_all_straight`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/Universal.marked_of_blocks`
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/Connected](Connected.md)
