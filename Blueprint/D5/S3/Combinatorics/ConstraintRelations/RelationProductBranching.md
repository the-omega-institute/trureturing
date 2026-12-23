# Branching in Opposite Products of Finite Relations

## Abstract

Consider two relations R and S on one finite set. The product R then S relates an input to an output when some intermediate point realizes both edges.

**Definition 1.1 (Branching row).**

Lean statement: `D5/S3/Combinatorics/ConstraintRelations/RelationProductBranching.BranchesAt`

*Formalization.* `D5/S3/Combinatorics/ConstraintRelations/RelationProductBranching.BranchesAt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A row branches when it relates its input to two distinct outputs.

**Theorem 1.2 (A shared intermediate or permutation factors).**

Lean statement: `D5/S3/Combinatorics/ConstraintRelations/RelationProductBranching.shared_middle_or_permutation_factors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ConstraintRelations/RelationProductBranching.shared_middle_or_permutation_factors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose R then S contains the graph of a permutation p. Either the paths from two distinct inputs to their outputs under p can use a common intermediate point, or R and S contain permutation graphs whose successive composition is p.

Choose an intermediate point for each edge of p. A collision yields the common intermediate point, so both inputs can reach both distinct outputs. If the assignment is injective, finiteness makes it a permutation. The second permutation is obtained by composing its inverse with p.

**Theorem 1.3 (Branching forced by a reverse product without an exact permutation graph).**

Lean statement: `D5/S3/Combinatorics/ConstraintRelations/RelationProductBranching.branching_of_nonpermutation_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ConstraintRelations/RelationProductBranching.branching_of_nonpermutation_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose R then S contains a permutation graph and S then R is unequal to every permutation graph. Then R followed by S has a branching row. Either it has two distinct branching rows, or S followed by R has a branching row as well.

A shared intermediate creates two branching rows in the forward product. In the factorization alternative, the reverse product contains the reverse composition of the two permutations. Its failure to equal that graph supplies an additional edge of one factor on some path. Extending that edge with the included permutation of the other factor produces branching in both products.

## References

- Truth anchor: `D5/S3/Combinatorics/ConstraintRelations/RelationProductBranching.BranchesAt`
- Truth anchor: `D5/S3/Combinatorics/ConstraintRelations/RelationProductBranching.branching_of_nonpermutation_reverse`
- Truth anchor: `D5/S3/Combinatorics/ConstraintRelations/RelationProductBranching.shared_middle_or_permutation_factors`
