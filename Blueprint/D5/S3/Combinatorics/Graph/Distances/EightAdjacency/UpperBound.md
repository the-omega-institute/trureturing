# Eight-adjacency generator repair

## Abstract

Eight-adjacency generator repair.

**Theorem 1.1 (The distinguishers in a test set).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/UpperBound.distinguishers_eq_outside_diff_union_endpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/UpperBound.distinguishers_eq_outside_diff_union_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For two distinct vertices, the distinguishers in a finite test set are the symmetric difference of their closed nonneighbor sets within the test set, together with the tested endpoints.

**Theorem 1.2 (Finite upper bound for the join).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/UpperBound.adim_join_eight_size`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/UpperBound.adim_join_eight_size` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Let a finite simple graph have a feasible eight-adjacency generator in its one-vertex join. Both minima are finite. If the base dimension is s, the join dimension is at most s plus one, plus the integer part of the number of triples of an s-element set divided by 20, plus seven times the sum of s, the number of pairs of an s-element set, and one. Outside vertices with six basis nonneighbors have disjoint triple charges. Smaller deficiencies with at least two basis nonneighbors have distinct pair charges, and at most one has fewer than two. Adding each six-deficient vertex supplies its seventh nonneighbor. Include seven nonneighbors for each other deficient vertex and then add the apex.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/UpperBound.adim_join_eight_size`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/UpperBound.distinguishers_eq_outside_diff_union_endpoints`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension](../JoinAdjacencyDimension.md)
