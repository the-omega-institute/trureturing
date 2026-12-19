# Integration of cyclic column differences

## Abstract

A skew table of cyclic differences has an alternating edge primitive over any additive commutative group.

**Theorem 1.1 (Alternating column primitive).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionPrimitive.exists_alternating_column_primitive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionPrimitive.exists_alternating_column_primitive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let F be a table indexed by two cyclic columns, with F(i,i) and F(i,next i) zero. If the differences F(i,next j) − F(i,j) are skew in i and j, then there is a table B with zero diagonal and B(i,j) = −B(j,i) satisfying B(next i,j) − B(i,j) + B(i,next i) = F(i,j). Integrating the differences over two initial segments gives B. Cyclic telescoping handles the seam.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionPrimitive.exists_alternating_column_primitive`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder](BipartiteLadder.md)
