# Clause interpretations for the octagon

## Abstract

Refuted formulas give the finite forcing obligations when their clauses have the prescribed witnesses.

**Theorem 1.1 (The bipartite alternative).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.bipartiteAlternative_of_refutation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.bipartiteAlternative_of_refutation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A falsified negative path clause gives the red path. A falsified positive cycle clause gives the blue cycle. Thus a crossing with neither witness satisfies any formula made of these clauses.

**Theorem 1.2 (The bipartite alternative with order clauses).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.bipartiteAlternative_of_ordered_refutation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.bipartiteAlternative_of_ordered_refutation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Order the rows and columns by simultaneously relabeling the crossing. A refutation of the path, cycle, and order clauses forces a path or cycle in the ordered crossing. The permutations carry its injective witness back to the original coloring.

**Theorem 1.3 (Exclusion of a marked matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.not_avoidingMatrix_of_refutation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.not_avoidingMatrix_of_refutation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive clauses encode candidate sets of leaves in a row. The negative clauses encode seven-vertex paths with marked endpoints and five unused marks. A falsified order clause forces equality of the earlier entries and a first inversion within a block. An avoiding matrix satisfies every clause, so an LRAT refutation excludes the matrix.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.bipartiteAlternative_of_ordered_refutation`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.bipartiteAlternative_of_refutation`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.not_avoidingMatrix_of_refutation`
- Dependency: [D5/S0/Certificates/LRATUnsatisfiable](../../../../../S0/Certificates/LRATUnsatisfiable.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced](Unbalanced.md)
