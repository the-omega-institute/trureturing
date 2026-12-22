# Combinatorial planar maps

## Abstract

A planar map consists of a rotation permutation on actual graph darts. It preserves the first vertex, and two darts with the same first vertex lie in one rotation cycle. Let o denote orbit count and alpha dart reversal. The signed integer equality o(rot) + o(alpha) + o(alpha times rot) = card(darts) + 2 holds. Facial succession is rotation after reversal.

**Definition 1.1 (Combinatorial planar maps).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore.PlanarMap`

*Formalization.* `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore.PlanarMap` (`✓ std3`).

*Citation.* PaperLib contributors (2026). *PaperLib, planar-map and rotation prerequisites at 73c76b4ba5589d4214cc55baeacc7d3984d29c86*. URL: <https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86>.

*Commentary.*

A planar map consists of a rotation permutation on actual graph darts. It preserves the first vertex, and two darts with the same first vertex lie in one rotation cycle. Let o denote orbit count and alpha dart reversal. The signed integer equality o(rot) + o(alpha) + o(alpha times rot) = card(darts) + 2 holds. Facial succession is rotation after reversal.

**Theorem 1.2 (Reachability within an induced graph).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore.reachable_induce_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore.reachable_induce_iff` (`✓ std3`). ∎

*Citation.* The Tau Ceti contributors (2026). *TauCeti, finite permutations and graph-connectivity prerequisites at d91980bdc255e6e50506be147ad9bcb88eb9fcc0*. URL: <https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0>.

*Commentary.*

Two vertices of an induced subgraph are reachable exactly when a walk between them in the original graph has its entire support within the vertex subset.

**Theorem 1.3 (Vertex connectivity by deleting small subsets).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore.isVertexConnected_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore.isVertexConnected_iff` (`✓ std3`). ∎

*Citation.* The Tau Ceti contributors (2026). *TauCeti, finite permutations and graph-connectivity prerequisites at d91980bdc255e6e50506be147ad9bcb88eb9fcc0*. URL: <https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0>.

*Commentary.*

A graph is k-vertex-connected exactly when its vertex cardinality is at least k plus one and deletion of any subset of extended cardinality less than k leaves a preconnected induced graph.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore.PlanarMap`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore.isVertexConnected_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore.reachable_induce_iff`
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/RibbonGraph/Contraction](../RibbonGraph/Contraction.md)
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/SwapFactors](../../../TauCeti/GroupTheory/Perm/SwapFactors.md)
