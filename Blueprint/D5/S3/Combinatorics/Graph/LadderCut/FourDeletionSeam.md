# Signed diagonal differences at the seam

## Abstract

For n ≥ 5, the signed difference between the two forward diagonal evaluations propagates around the ladder.

**Definition 1.1 (Propagated rail labels).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam.diagonalRow`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam.diagonalRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Keep the rail label on even columns and exchange it on odd columns.

**Theorem 1.2 (Constancy of the signed difference).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam.diagonal_evaluation_signed_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam.diagonal_evaluation_signed_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume cyclic differences for disjoint boundaries are skew and a meeting triangle has equal evaluations along its two diagonals. Away from the endpoints, the propagated true-minus-false difference equals the corresponding difference at column zero with third column two steps forward.

**Theorem 1.3 (Rail independence on the odd seam).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam.diagonal_evaluation_row_independent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam.diagonal_evaluation_row_independent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With zero values at the endpoint columns and the same skew and meeting identities, the odd seam forces the common signed difference to vanish. Thus both rail evaluations agree for every boundary and third column.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam.diagonalRow`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam.diagonal_evaluation_row_independent`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam.diagonal_evaluation_signed_difference`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows](BipartiteLadderRows.md)
