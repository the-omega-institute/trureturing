# Clause interpretations for the octagon

## Abstract

Refuted formulas give the finite forcing obligations when their clauses have the prescribed witnesses.

**Theorem 1.1 (The bipartite alternative).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.bipartiteAlternative_of_refutation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.bipartiteAlternative_of_refutation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A falsified negative path clause gives the red path. A falsified positive cycle clause gives the blue cycle. Thus a crossing with neither witness satisfies any formula made of these clauses.

**Theorem 1.2 (Exclusion of a marked matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.not_avoidingMatrix_of_refutation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.not_avoidingMatrix_of_refutation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under avoidance, every row and path clause holds. A falsified mixed clause forces equality of the earlier entries and a first inversion, contradicting the row or column order. A refutation of such a formula therefore excludes the avoiding matrix.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.bipartiteAlternative_of_refutation`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.not_avoidingMatrix_of_refutation`
- Dependency: [D5/S0/Certificates/LRATUnsatisfiable](../../../../../S0/Certificates/LRATUnsatisfiable.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced](Unbalanced.md)
