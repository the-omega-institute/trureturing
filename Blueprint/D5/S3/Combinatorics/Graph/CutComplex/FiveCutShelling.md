# Shellability of the five-cut complex

## Abstract

Five-cut shellability of subcubic graphs without four- or five-cycles.

**Theorem 1.1 (Five-cut shellability under a degree bound and two cycle exclusions).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FiveCutShelling.hasCutShelling_five_of_maxDegree_le_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CutComplex/FiveCutShelling.hasCutShelling_five_of_maxDegree_le_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite simple graph with decidable vertex equality and adjacency, maximum degree at most three, no four-cycle, and no five-cycle through any vertex has a shellable five-cut complex, including the void case.

Order the disconnected five-sets by least vertex and then by neighbors, contacts, and free vertices. A blocked insertion of a smaller least vertex forces a five-cycle through the inserted vertex under the degree bound. Sets with the same least vertex use `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.exchange_same_neighbors` or `D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors.exchange_mixed_neighbors`.

The resulting exchange order gives a ridge shelling through `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.hasCutShelling_iff_exists_exchange_order`.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.hasCutShelling_iff_exists_exchange_order`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveCutShelling.hasCutShelling_five_of_maxDegree_le_three`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors.exchange_mixed_neighbors`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.exchange_same_neighbors`
- Dependency: [D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors](FiveMixedNeighbors.md)
- Dependency: [D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling](FourCutShelling.md)
