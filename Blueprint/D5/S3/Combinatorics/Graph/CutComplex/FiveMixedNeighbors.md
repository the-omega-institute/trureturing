# Exchange with different minimum neighbors

## Abstract

Exchange of disconnected five-sets with different minimum neighbors.

**Definition 1.1 (A five-cycle through a vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors.HasFiveCycleAt`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors.HasFiveCycleAt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A cycle through w consists of w and four further distinct vertices with consecutive edges and an edge back to w.

**Theorem 1.2 (Exchange for different neighbor sets).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors.exchange_mixed_neighbors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors.exchange_mixed_neighbors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S and T be disconnected five-sets containing u, with different neighbor sets at u, and S before T in the comparison at u. The ambient graph is simple and linearly ordered. The neighbors of u form a finite type, u has degree at most three, there is no four-cycle, and no five-cycle passes through u. Then the two sets satisfy `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SameMinimumExchange`.

If the tails agree, use the earlier set as the exchange witness. Otherwise use a vertex from the earlier tail outside the later tail and split by the number of neighbors of u in the later set.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors.HasFiveCycleAt`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors.exchange_mixed_neighbors`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SameMinimumExchange`
- Dependency: [D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum](FiveSameMinimum.md)
