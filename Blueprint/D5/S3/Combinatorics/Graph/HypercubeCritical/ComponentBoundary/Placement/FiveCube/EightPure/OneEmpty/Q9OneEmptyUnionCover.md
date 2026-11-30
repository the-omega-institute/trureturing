# An orbit reduction with one empty chosen fibre

## Abstract

Fifteen uncoloured layouts account for the one-empty case, and each two-colour assignment violates the incidence bounds.

**Theorem 1.1 (Fifteen uncoloured layouts remain).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyUnionCover.exists_remaining_layout`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyUnionCover.exists_remaining_layout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This reduction concerns the 258-vertex branch of Hong, Wu and Xia’s Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2

Translations and coordinate permutations act jointly on the eight pure masks and the empty mask. The same permutation acts on the transverse incidence directions. The uncoloured population, degree and capacity rows eliminate every orbit outside the fifteen listed layouts.

**Theorem 1.2 (The one-empty layouts admit no two-colour incidence profile).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyCover.no_one_empty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyCover.no_one_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the eight pure masks split into two nonempty, disjoint colour classes and the single empty mask lies outside their union. An admissible profile records the chosen and opposite populations and the free and transverse incidence counts for each colour. Its sum satisfies the uncoloured bounds, so the same translation and coordinate permutation put the profile on one of the fifteen uncoloured layouts.

Each layout has 254 nonempty proper subsets of its pure masks. Assigning one colour to such a subset determines the other colour on its complement. The orbit tables check that every assignment reaches a listed representative by a translation, a coordinate permutation and, when needed, a swap of colours. For each representative, a nonnegative combination of admissible incidence inequalities yields a contradiction.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyCover.no_one_empty`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyUnionCover.exists_remaining_layout`
