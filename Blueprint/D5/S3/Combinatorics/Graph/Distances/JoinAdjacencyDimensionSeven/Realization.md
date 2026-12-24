# Graph realization of separated five-point blocks

## Abstract

Five-point blocks determine the adjacencies of the vertices forced into a join generator.

**Definition 1.1 (The 42-vertex graph H₇,₇).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.H77`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.H77` (`✓ std3`).

*Citation.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Use seven rows of six vertices each. Two vertices are adjacent when their rows differ and either their columns differ or both columns are zero. With r rows and c other columns besides column zero, distinct vertices have at least min(r + 1, 2c) distinguishers. For a same-row pair, the endpoints and the other entries in one nonzero endpoint column supply r + 1 witnesses. For a different-row pair, each endpoint row supplies the c entries outside the opposite endpoint column. In H₇,₇ this gives at least eight distinguishers. A vertex’s own row supplies six nonneighbors, including itself.

**Definition 1.2 (Graph from a block family).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.realization`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.realization` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Completely join m copies of the 42-vertex graph. Add a clique with one vertex per block and make each block vertex adjacent to every gadget point outside its block.

**Definition 1.3 (Conditions on the blocks).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.BlockConditions`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.BlockConditions` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Every block contains five points, distinct blocks share at most one point, and each block meets each gadget in at most one point.

**Theorem 1.4 (Conditions for a finite set of blocks).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.family_blocks_conditions`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.family_blocks_conditions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Equip a finite set of five-point blocks with pairwise intersection at most one and at most one point from any gadget per block. Indexing the family by membership gives the three conditions.

**Theorem 1.5 (A feasible 7-generator for the join).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.join_generator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.join_generator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For a finite indexed family satisfying the block conditions, all realized graph vertices together with the apex form a 7-adjacency generator. In the base graph the gadget points already distinguish all old pairs. Each apex comparison has at least seven distinguishers in the full join.

**Theorem 1.6 (Base generator of size 42m).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.adim_base_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.adim_base_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For a finite indexed family satisfying the block conditions, the 7-adjacency dimension of the realized graph is at most 42m, the size of the set of gadget vertices.

**Theorem 1.7 (The block vertices and apex are forced).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.adim_excess_ge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.adim_excess_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For a nonempty finite indexed family satisfying the block conditions, the excess of the join is at least the block count plus one minus 42m, with subtraction truncated at zero. Comparing a block vertex with the apex gives exactly seven distinguishers. These are the five points, the block vertex and the apex. Every join generator must contain them.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.BlockConditions`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.H77`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.adim_base_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.adim_excess_ge`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.family_blocks_conditions`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.join_generator`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.realization`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension](../JoinAdjacencyDimension.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BlockGraph](../SixAdjacency/BlockGraph.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/UpperBound](../SixAdjacency/UpperBound.md)
