# Feasibility and forced vertices in the join

## Abstract

Feasibility and forced vertices in the join.

**Theorem 1.1 (The full join is a generator).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator.join_univ_generator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator.join_univ_generator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For four-point transverse blocks meeting pairwise in at most one point, the full join is a six-adjacency generator. The old vertices distinguish old pairs. Every base vertex has at least five base nonneighbors, which distinguish it from the apex together with the apex itself.

**Theorem 1.2 (Every join vertex is forced).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator.join_generator_eq_univ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator.join_generator_eq_univ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the base is nonempty and each block has four points, every six-adjacency generator of the join contains the full vertex set. The apex and block pairs force the block vertices and all covered points. An uncovered point has exactly five base nonneighbors, so its pair with the apex forces that point and the apex.

**Theorem 1.3 (Excess from the block count).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator.adim_excess_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator.adim_excess_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty base with four-point transverse blocks meeting pairwise in at most one point, the join excess is at least the number of blocks plus one. The base has a generator of size nine times the number of copies. The join dimension is its order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator.adim_excess_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator.join_generator_eq_univ`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator.join_univ_generator`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BaseGenerator](BaseGenerator.md)
