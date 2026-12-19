# Exchange within a common minimum

## Abstract

Exchange for disconnected four-sets with a common least vertex.

**Definition 1.1 (First difference of two sets).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.FirstDifference`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.FirstDifference` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Some element of the first set outside the second has rank smaller than every element of the second outside the first.

**Definition 1.2 (Tail rank for a single neighbor).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.oneNeighborRank`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.oneNeighborRank` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a sole neighbor b of the minimum within the deleted set, rank each tail vertex by its adjacency to b and then by the vertex order. Nonneighbors of b come first.

**Definition 1.3 (Neighbors within the deleted set).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.minimumNeighbors`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.minimumNeighbors` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Select the vertices of the set that are adjacent to the specified minimum u.

**Definition 1.4 (Tail of a deleted set).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.minimumTail`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.minimumTail` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Remove u and its neighbors from the deleted set.

**Definition 1.5 (Tail comparison for a fixed neighbor set).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.TailBefore`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.TailBefore` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compare tails by first difference in oneNeighborRank when the common neighbor set is a singleton. For every other neighbor set, use first difference in vertex order.

**Definition 1.6 (Comparison at a common minimum).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.SameMinimumBefore`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.SameMinimumBefore` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compare neighbor counts first, then neighbor sets by first difference in vertex order. When the neighbor sets agree, use the tail comparison.

**Definition 1.7 (Exchange witness in the block).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.SameMinimumExchange`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.SameMinimumExchange` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The witness U is a disconnected four-set containing u and contained in S ∪ T. It precedes T in the comparison at u and satisfies U ∖ T = {w} for some w ∈ S ∖ T. Containment in S ∪ T keeps u least whenever u is least in both inputs.

**Theorem 1.8 (Exchange for compared four-sets containing u).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.exchange_same_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.exchange_same_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S and T be disconnected four-sets containing u, with S before T in the comparison at u. The theorem assumes the neighbors of u form a finite type, u has degree at most three, and the simple graph has no four-cycle.

Equal neighbor sets reduce the exchange to the tail comparison. Different neighbor sets use the mixed-neighbor exchange. Both cases produce a witness satisfying `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.SameMinimumExchange`.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.FirstDifference`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.SameMinimumBefore`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.SameMinimumExchange`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.SameMinimumExchange`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.TailBefore`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.exchange_same_minimum`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.minimumNeighbors`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.minimumTail`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.oneNeighborRank`
- Dependency: [D5/S3/Combinatorics/Graph/CutComplex/CutShelling](CutShelling.md)
