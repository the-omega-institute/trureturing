# Exchange with fixed minimum neighbors

## Abstract

Exchange of disconnected five-sets with fixed minimum neighbors.

**Definition 1.1 (Adjacency to a set).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.Touches`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.Touches` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A vertex touches a set if it is adjacent to one of its members.

**Definition 1.2 (Contacts of the minimum's neighbors).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.minimumContacts`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.minimumContacts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Among the vertices of the deleted set distinct from u and nonadjacent to u, take those that touch the neighbors of u in that set.

**Definition 1.3 (Free vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.minimumFree`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.minimumFree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the remaining vertices of the tail, which miss every neighbor of u in the set.

**Definition 1.4 (Order of free vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.freeRank`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.freeRank` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use vertex order. When the neighbor set and the contact set each have one member, put the vertices nonadjacent to the sole contact first.

**Definition 1.5 (Comparison of finite subsets).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SizeThenLex`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SizeThenLex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compare cardinality first. For equal sizes the least vertex in the symmetric difference belongs to the earlier set.

**Definition 1.6 (Comparison at u).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SameMinimumBefore`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SameMinimumBefore` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compare the neighbor sets by size and lexicographic order. If they agree, compare the contact sets the same way. If those agree, compare the free sets using their rank.

**Definition 1.7 (Exchange at u).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SameMinimumExchange`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SameMinimumExchange` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Find a disconnected five-set U containing u, contained in S ∪ T and earlier than T in the comparison at u. Require U ∖ T = {x} for some x ∈ S ∖ T.

**Theorem 1.8 (Reconstruction from the three parts).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.reconstruct_free`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.reconstruct_free` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite set containing u is the union of {u}, its neighbors of u, its contacts, and its free vertices. This decomposition identifies the set from the three parts in the comparison at u.

**Theorem 1.9 (Exchange for equal neighbor sets).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.exchange_same_neighbors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.exchange_same_neighbors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a finite linearly ordered simple graph with decidable adjacency, suppose every vertex has degree at most three and there is no four-cycle. If S and T are disconnected five-sets containing u with identical neighbor sets at u, and S precedes T at u, they satisfy `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SameMinimumExchange`.

The proof compares the contact sets first. When there is one neighbor and one contact and the free sets are pairs, the free-set exchange uses the one-neighbor tail exchange.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SameMinimumBefore`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SameMinimumExchange`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SameMinimumExchange`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.SizeThenLex`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.Touches`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.exchange_same_neighbors`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.freeRank`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.minimumContacts`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.minimumFree`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.reconstruct_free`
- Dependency: [D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum](FourSameMinimum.md)
