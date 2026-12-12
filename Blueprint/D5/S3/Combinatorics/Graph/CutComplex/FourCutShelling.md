# Four-cut shellability in graphs of maximum degree three

## Abstract

Four-cut shellability for finite simple graphs of maximum degree at most three with no four-cycle.

**Theorem 1.1 (A finite subcubic graph with no four-cycle has a shellable four-cut complex).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling.hasCutShelling_four_of_maxDegree_le_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling.hasCutShelling_four_of_maxDegree_le_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be a finite simple graph of maximum degree at most three with no four-cycle, in the sense of `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.NoFourCycle`. Then G has a four-cut shelling, including the void case. The Lean theorem takes decidable vertex equality and adjacency. It chooses a vertex order internally from finiteness.

Order disconnected four-sets first by their least vertex and then by their neighbor and tail comparison at that vertex. When the minima differ, insert the earlier minimum into the later set. If every one-vertex replacement connected the induced graph, the inserted vertex would have four neighbors or the graph would have a four-cycle.

When the minima agree, `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.exchange_same_minimum` supplies a replacement in that block. The combined exchanges give the facet order by `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.hasCutShelling_iff_exists_exchange_order`.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.NoFourCycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.hasCutShelling_iff_exists_exchange_order`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling.hasCutShelling_four_of_maxDegree_le_three`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.exchange_same_minimum`
- Dependency: [D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum](FourSameMinimum.md)
