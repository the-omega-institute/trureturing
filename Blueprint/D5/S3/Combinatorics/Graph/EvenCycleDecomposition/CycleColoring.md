# Colored even cycle decompositions

## Abstract

Cyclic words encode simple even cycles and their exact colored edge partitions.

**Definition 1.1 (Cyclic words).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.CycleWord`

*Formalization.* `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.CycleWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

A word stores a natural number and a map from cyclic positions to vertices in Fin n. The number of positions is the stored number plus four. The edges join successive positions, including the last to the first, with endpoints in nondecreasing order.

**Definition 1.2 (Simple even cycles).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.IsEvenCycle`

*Formalization.* `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.IsEvenCycle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

A word represents a simple even cycle when its length is even and its vertex map is injective.

**Theorem 1.3 (Unique position of each edge).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.edgeAt_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.edgeAt_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

In a simple even cycle, two distinct cyclic positions cannot give the same undirected edge. Equal pairs would identify either the starting positions or both positions after swapping the endpoints. The second possibility would make two successor steps return to their start.

**Theorem 1.4 (Cycles inside closed vertex sets).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.internal_filter_eq_edges_or_empty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.internal_filter_eq_edges_or_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

If membership of a vertex set agrees at the endpoints of every edge of a cyclic word, traversal around the word propagates membership from its first vertex. The internal edge set is then the whole edge set of the word or empty.

**Definition 1.5 (Exact colored partitions).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.IsDecomposition`

*Formalization.* `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.IsDecomposition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

The family must consist of simple even cycles. Their edge sets are pairwise disjoint and their union equals the specified graph edge set. Distinct cycles of the same color have disjoint vertex sets.

**Theorem 1.6 (The cycle containing an edge).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.mem_graph_iff_existsUnique_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.mem_graph_iff_existsUnique_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

An edge belongs to the graph precisely when exactly one cycle of the decomposition contains it.

**Theorem 1.7 (Degree in one color).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.colorDegree_eq_zero_or_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.colorDegree_eq_zero_or_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

A vertex belongs to at most one cycle of a given color. Its degree in that color is zero when it is absent from every such cycle and two when it lies on one.

**Theorem 1.8 (Parity inside a set).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.even_internal_colorEdges`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.even_internal_colorEdges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

If no edge of the specified color crosses a vertex set, the internal edges of that color form a disjoint union of whole even cycles. Their number is even.

**Definition 1.9 (Existence with a given palette).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.HasColoredEvenCycleDecomposition`

*Formalization.* `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.HasColoredEvenCycleDecomposition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

The predicate asks for a finite family satisfying the decomposition conditions with colors drawn from Fin k. A palette of size k can have unused colors.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.CycleWord`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.HasColoredEvenCycleDecomposition`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.IsDecomposition`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.IsEvenCycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.colorDegree_eq_zero_or_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.edgeAt_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.even_internal_colorEdges`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.internal_filter_eq_edges_or_empty`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.mem_graph_iff_existsUnique_cycle`
