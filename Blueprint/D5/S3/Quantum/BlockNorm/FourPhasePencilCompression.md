# Four-phase pencil compression

## Abstract

Four phase bounds imply contractivity of the lower triangular pencil block.

**Theorem 1.1 (Energy of three coefficients).**

Lean statement: `D5/S3/Quantum/BlockNorm/FourPhasePencilCompression.sum_sq_coefficients_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/BlockNorm/FourPhasePencilCompression.sum_sq_coefficients_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A and B be linear maps between complex inner-product spaces. Suppose A + z B is contractive at each of the four phases 1, minus 1, i, and minus i. For vectors x and y, the sum of the squared norms of A x, A y + B x, and B y is at most the sum of the squared norms of x and y. Apply the pencil to x + z y and average the four norm inequalities. The parallelogram identity cancels the mixed pairings.

**Theorem 1.2 (Contractivity of the two-slot lower triangular block).**

Lean statement: `D5/S3/Quantum/BlockNorm/FourPhasePencilCompression.norm_fromBlocks_lowerToeplitz_le_one_of_four_phases`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/BlockNorm/FourPhasePencilCompression.norm_fromBlocks_lowerToeplitz_le_one_of_four_phases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let C and W be square complex matrices with four phase bounds. The Euclidean operator norm of C + W, C minus W, C + iW, and C minus iW is at most one. Then the lower triangular two-slot block with C on the diagonal and W in the lower-left slot also has norm at most one. Apply the four pencils to the complex vector polynomial x + z y. Average the squared norm and separate the three output coefficients by the parallelogram identity. The first two coefficients are the block action.

## References

- Truth anchor: `D5/S3/Quantum/BlockNorm/FourPhasePencilCompression.norm_fromBlocks_lowerToeplitz_le_one_of_four_phases`
- Truth anchor: `D5/S3/Quantum/BlockNorm/FourPhasePencilCompression.sum_sq_coefficients_le`
