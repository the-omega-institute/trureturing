# From straight-line planarity to a marked layout

## Abstract

Every connected simple graph on Fin n that admits a strict straight-line planar drawing has a marked integer layout. Orders below three are treated directly. For larger orders the Euclidean drawing defines an angular rotation with signed Euler characteristic two, a maximal planar-map supergraph is two-connected, and its near-triangulation gives the layout.

**Theorem 1.1 (Marked layouts of two-connected maps).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/Connected.marked_of_planarMap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/Connected.marked_of_planarMap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

A two-vertex-connected planar map of order at least three may be completed to a near-triangulation preserving the marked outer edge. The enumerated simple boundary and canonical ordering provide a marked layout, which restricts to the original graph.

**Theorem 1.2 (Maximal connected planar maps are two-connected).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/Connected.maximal_planarMap_two_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/Connected.maximal_planarMap_two_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

If a connected finite simple graph on at least three vertices admits a planar map and is maximal among planar-map supergraphs on those vertices, then deleting any one vertex leaves it connected. A cut vertex would have consecutive rotation neighbors in different components, allowing a new chord along the common face and contradicting maximality.

**Theorem 1.3 (From straight-line planarity to a marked layout).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/Connected.marked_connected_straight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/Connected.marked_connected_straight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

Every connected simple graph on Fin n that admits a strict straight-line planar drawing has a marked integer layout. Orders below three are treated directly. For larger orders the Euclidean drawing defines an angular rotation with signed Euler characteristic two, a maximal planar-map supergraph is two-connected, and its near-triangulation gives the layout.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/Connected.marked_connected_straight`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/Connected.marked_of_planarMap`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/Connected.maximal_planarMap_two_connected`
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook](CanonicalBook.md)
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalNear](External/CanonicalNear.md)
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/PlanarIncidence/StraightLineEuler](External/PaperLib/Combinatorics/PlanarIncidence/StraightLineEuler.md)
