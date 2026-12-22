# Restriction to subgraphs

## Abstract

A marked layout of a spanning supergraph restricts to each subgraph on the same labels. The ranks remain injective and every requirement about existing edges is inherited.

**Theorem 1.1 (Marked layout from a spine insertion schedule).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook.marked_of_schedule`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook.marked_of_schedule` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

A schedule has positive order n, starts with the singleton contour containing label zero, and for each k with k+1 less than n decomposes the old contour into (L ++ [a]) ++ (D ++ R). The new contour is (L ++ [a]) ++ (new :: R). Every earlier neighbor of the new label is a, belongs to D, or belongs to the first position of R. Inductively shifting old ranks and placing the new incident marks maintains a marked layout and the visibility invariant of the contour. The final marked layout is on all vertices.

**Theorem 1.2 (Canonical orderings give marked layouts).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook.marked_canonical`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook.marked_canonical` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

For any canonical ordering of a graph, the sequence of contour insertions gives a spine schedule. The initial triangle, contiguous earlier neighbors, and replacement of the absorbed contour interval establish the schedule, which produces a marked layout on the original labels.

**Theorem 1.3 (Restriction to subgraphs).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook.marked_subgraph`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook.marked_subgraph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

A marked layout of a spanning supergraph restricts to each subgraph on the same labels. The ranks remain injective and every requirement about existing edges is inherited.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook.marked_canonical`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook.marked_of_schedule`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook.marked_subgraph`
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/External/ShiftAlgorithm](External/ShiftAlgorithm.md)
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts](RankLayouts.md)
