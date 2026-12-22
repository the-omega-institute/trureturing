# The graph witnesses for Diko–Mazák Question 1

## Abstract

Two simple regular graphs with even edge counts remain connected after any single vertex deletion.

Each of the five blocks consists of a center and four disjoint gadgets. Each edge of the complete graph on the centers pairs two gadgets and joins their terminals. Strictly increasing endpoint pairs store the undirected edges.

**Theorem 1.1 (Regularity).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore.regular`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore.regular` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

The graph at degree six has 150 vertices of degree six, and the graph at degree eight has 190 vertices of degree eight.

**Theorem 1.2 (Edge counts).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore.edgeFinset_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore.edgeFinset_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

The degree sum counts each edge twice, giving 450 edges in degree six and 760 in degree eight.

**Theorem 1.3 (Connectivity after deleting any vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore.connected_delete`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore.connected_delete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

At each offset within a block, one of two spanning trees has a leaf at that offset. The parent edges and strictly decreasing depths certify the paths to the root that survive removal of the leaf. Rotation of the five blocks is a graph automorphism that carries the leaf to any vertex at the same offset.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore.connected_delete`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore.edgeFinset_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore.regular`
- Dependency: [D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring](CycleColoring.md)
