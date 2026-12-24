# Splitting with a common range summand

## Abstract

Split linear maps with free cokernel.

**Theorem 1.1 (Range, kernel and cokernel coordinates).**

Lean statement: `D5/S3/LinearAlgebra/IntegralSplit.exists_split`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/IntegralSplit.exists_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over a principal ideal domain, assume that the target is finite free and the cokernel is free. The range is free by the submodule basis theorem. Projective lifting splits the surjections onto the range and cokernel. In the resulting coordinates the first source coordinate is the range restriction, the second target coordinate is the quotient map, and the original map sends a pair (r, k) to (r, 0).

**Theorem 1.2 (Inverse changes of basis).**

Lean statement: `D5/S3/LinearAlgebra/IntegralSplit.exists_block_matrix`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/IntegralSplit.exists_block_matrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given finite bases for the source and target, transport product bases using the split equivalences and use the same range basis on both sides. The left change of basis takes original target coordinates to split coordinates. The right change takes split source coordinates to original coordinates. Both matrices have two-sided inverses, and their product with the original matrix between them is the range identity block with three zero blocks. The indices of the remaining blocks are the kernel and cokernel ranks.

## References

- Truth anchor: `D5/S3/LinearAlgebra/IntegralSplit.exists_block_matrix`
- Truth anchor: `D5/S3/LinearAlgebra/IntegralSplit.exists_split`
