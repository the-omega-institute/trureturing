# Repairing six-adjacency generators

## Abstract

Repairing six-adjacency generators.

**Theorem 1.1 (Repair with a pair budget).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/UpperBound.repair_six_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/UpperBound.repair_six_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a six-adjacency generator of a finite simple graph H with feasible join. Its lift with the apex extends to a join generator of size at most |S| + 1 + ⌊binom(|S|,2)/6⌋ + 5(1 + 2|S|). Two four-element outside sets of vertices outside S share at most one point, so each occupies six distinct pairs. Adding each such vertex repairs its deficiency. The remaining deficient vertices require at most five additions each.

**Theorem 1.2 (Bound on the attained join dimension).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/UpperBound.adim_join_six_size`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/UpperBound.adim_join_six_size` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under join feasibility both dimensions are attained. If the base dimension is t, the join dimension is at most t + 1 + ⌊binom(t,2)/6⌋ + 5(1 + 2t). Apply the extension bound to a minimum base generator.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/UpperBound.adim_join_six_size`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/UpperBound.repair_six_extension`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension](../JoinAdjacencyDimension.md)
