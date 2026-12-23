# Deleting a vertex of a two-connected map

## Abstract

A finite two-connected planar map gives a planar map on the induced graph with one vertex removed. Its rotation skips the deleted darts and the resulting Euler equation follows from the vertex deletion identities.

**Definition 1.1 (Deleting a vertex of a two-connected map).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMap.deleteVertex`

*Formalization.* `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMap.deleteVertex` (`✓ std3`).

*Citation.* PaperLib contributors (2026). *PaperLib, planar-map and rotation prerequisites at 73c76b4ba5589d4214cc55baeacc7d3984d29c86*. URL: <https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86>.

*Commentary.*

A finite two-connected planar map gives a planar map on the induced graph with one vertex removed. Its rotation skips the deleted darts and the resulting Euler equation follows from the vertex deletion identities.

**Definition 1.2 (Outgoing darts and neighbors).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMap.dartFstEquivNeighborSet`

*Formalization.* `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMap.dartFstEquivNeighborSet` (`✓ std3`).

*Citation.* The Tau Ceti contributors (2026). *TauCeti, finite permutations and graph-connectivity prerequisites at d91980bdc255e6e50506be147ad9bcb88eb9fcc0*. URL: <https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0>.

*Commentary.*

The darts having a specified first vertex are equivalent to its neighbor set. Map a dart to its second vertex and reconstruct the unique dart from the corresponding neighbor.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMap.dartFstEquivNeighborSet`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMap.deleteVertex`
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore](ThomassenPlanarMapCore.md)
