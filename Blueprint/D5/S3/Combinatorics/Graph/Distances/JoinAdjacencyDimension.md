# Adjacency dimension under a single-vertex join

## Abstract

Finite-set repairs for adjacency generators after adding a universal vertex.

**Definition 1.1 (Adjacency distance).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adjDistance`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adjDistance` (`✓ std3`).

*Citation.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Adjacency distance is zero for equal vertices, one for adjacent vertices, and two for distinct nonadjacent vertices.

**Definition 1.2 (Distinguishers in a finite set).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.distinguishers`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.distinguishers` (`✓ std3`).

*Citation.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Filter a finite set S to the vertices with different adjacency distances to x and y.

**Definition 1.3 (Adjacency generator).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.Generator`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.Generator` (`✓ std3`).

*Citation.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

A finite set S is a k-adjacency generator when each distinct pair has at least k distinguishers in S.

**Definition 1.4 (Outside the open neighborhood).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.outside`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.outside` (`✓ std3`).

*Citation.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

The set Aₓ retains the members of S outside the open neighborhood of x. It contains x whenever x belongs to S.

**Definition 1.5 (Single-vertex join).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.joinOne`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.joinOne` (`✓ std3`).

*Citation.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

The old vertices are embedded by some and keep their edges. The new vertex none is adjacent to every old vertex.

**Definition 1.6 (Adjacency dimension).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim` (`✓ std3`).

*Citation.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Take the extended-natural infimum of the cardinalities of all k-adjacency generators. It is attained whenever a generator exists and is infinity otherwise.

**Theorem 1.7 (Neighborhood formula).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.mem_distinguishers_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.mem_distinguishers_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For distinct x and y, the distinguishers in S are its intersection with the union of {x,y} and the symmetric difference of the two open neighborhoods.

**Theorem 1.8 (Generators containing the new vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.generator_join_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.generator_join_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

The lift of S together with the new vertex generates the join precisely when S generates H and |Aₓ| + 1 ≥ k for each old vertex x. The new vertex distinguishes every pair involving it and contributes zero to each old pair.

**Theorem 1.9 (Upper bound from a generator).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_le_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_le_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

The dimension is at most the cardinality of each k-adjacency generator.

**Theorem 1.10 (Dimension from a minimum).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_eq_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

A k-adjacency generator whose cardinality is at most that of every k-adjacency generator realizes the dimension.

**Theorem 1.11 (Attainment).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.exists_basis`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.exists_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

If a k-adjacency generator exists, some generator realizes the dimension.

**Theorem 1.12 (Repair at k = 4).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.repair_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.repair_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For a 4-generator S of a finite simple graph H with feasible join, there is a 4-generator T of the join with |T| ≤ |S| + max(4, 1 + ⌊|S|/2⌋).

Old-pair distinguishers lie in Aₓ ∪ Aᵧ. If two distinct vertices have |Aₓ| and |Aᵧ| at most two, their sets have size two and are disjoint. With at least two deficiencies, the disjoint sets pay for adding one old vertex per deficiency. A lone deficient vertex costs at most three old vertices. Then add the universal vertex.

**Theorem 1.13 (Repair at k = 5).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.repair_five`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.repair_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For a 5-generator S of a finite simple graph H with feasible join, there is a 5-generator T of the join with 3|T| ≤ 4|S| + 12.

An overlap between two size-three outside sets is a singleton at an endpoint in S, with the other endpoint outside S and nonadjacent. Adding the outside endpoint repairs both. Charge the pairwise disjoint size-three sets of the outside vertices and of the inside vertices without such a partner. At most one deficiency has size at most two, and a deficiency of size below two excludes all size-three deficiencies.

**Theorem 1.14 (Size bound at k = 4).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_four_size`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_four_size` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For finite H with feasible join, the dimensions of H and its join are attained natural numbers s and u with u ≤ s + max(4, 1 + ⌊s/2⌋).

**Theorem 1.15 (Additive four bound through order eleven).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_four_additive_of_card_le_eleven`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_four_additive_of_card_le_eleven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For finite H of order at most eleven whose join has a 4-generator, the join dimension is at most the dimension of H plus four.

The size bound suffices when s ≤ 7. When s ≥ 8, the entire join has at most twelve vertices and is a 4-generator by feasibility and monotonicity.

**Theorem 1.16 (The two slope bounds in Remark 7.4).**

$$\forall (V : Type) [\operatorname{DecidableEq}\left(V\right)] (H : \operatorname{SimpleGraph}\left(V\right)) [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(H\right)\right)] [\operatorname{Finite}\left(V\right)], ((\exists T : \operatorname{Finset}\left(\operatorname{Option}\left(V\right)\right), \operatorname{Generator}\left(\operatorname{joinOne}\left(H\right), 4, T\right)) \implies 2 \cdot \operatorname{adim}\left(\operatorname{joinOne}\left(H\right), 4\right) \leq 3 \cdot \operatorname{adim}\left(H, 4\right) + 4) \land ((\exists T : \operatorname{Finset}\left(\operatorname{Option}\left(V\right)\right), \operatorname{Generator}\left(\operatorname{joinOne}\left(H\right), 5, T\right)) \implies 3 \cdot \operatorname{adim}\left(\operatorname{joinOne}\left(H\right), 5\right) \leq 4 \cdot \operatorname{adim}\left(H, 5\right) + 12)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_scaled` (`✓ std3`). ∎

*Resolves.* `Problems/khan-hayat-haidar-2026-remark-7-4-join-slopes` (proved) by `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_scaled`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khan-hayat-haidar-2026-remark-7-4-join-slopes","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_scaled","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

The bounds are in the extended naturals and each implication requires feasibility at its own multiplicity. Feasibility gives attained dimensions, so the constants in the source question can be taken as d₄ = 2 and d₅ = 4. The source assumes positive order and allows disconnected graphs. The bounds extend to empty H, where both H and its singleton join have dimension zero.

**Theorem 1.17 (Enlarging a generator).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.generator_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.generator_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Every finite superset of a k-adjacency generator is also a k-adjacency generator.

**Theorem 1.18 (Distinguishers from the apex).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.join_distinguishers_new`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.join_distinguishers_new` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Lift S into the join and include the apex. The distinguishers of the apex and the original vertex x are the apex and the vertices of S outside the open neighborhood of x.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.Generator`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_eq_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_four_additive_of_card_le_eleven`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_four_size`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_scaled`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_le_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adjDistance`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.distinguishers`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.exists_basis`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.generator_join_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.generator_mono`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.joinOne`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.join_distinguishers_new`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.mem_distinguishers_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.outside`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.repair_five`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.repair_four`
- Dependency: [D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin](../RemovableMatching/CompleteJoin.md)
