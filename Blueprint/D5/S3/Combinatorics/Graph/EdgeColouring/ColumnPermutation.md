# Unit displacements on residual column offsets

## Abstract

Residual column offsets admit unit-displacement permutations at every odd modulus of size at least five.

**Definition 1.1 (Modulus five).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.witness5`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.witness5` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The residual offsets form the cycle 3, 2, 4. The distinguished transition sends 3 to 2.

**Definition 1.2 (Modulus seven).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.witness7`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.witness7` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The permutation swaps 4 and 6 and cycles through 2, 3, 5. The distinguished transition sends 4 to 6.

**Theorem 1.3 (Unit displacement of the scaled step).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.scaledStep_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.scaledStep_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplication by four changes the excluded offsets to 0 and 4. For odd n at least nine, the step swaps 1 with n−1 and 2 with 3, cycles 5, 6, 7, and pairs the remaining consecutive residues. It stays in the allowed range and every signed displacement is congruent to ±1 or ±2 modulo n.

**Definition 1.4 (Odd moduli of size at least nine).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.witnessOdd`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.witnessOdd` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The inverse reverses the cycle through 5, 6, 7 and repeats each pair swap. Conjugation by multiplication by the unit four gives the permutation on offsets other than 0 and 1 and preserves unit displacement.

**Theorem 1.5 (Distinguished transition).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.witnessOdd_half`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.witnessOdd_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If four times the input offset is 2, four times the output offset is 3.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.scaledStep_spec`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.witness5`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.witness7`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.witnessOdd`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.witnessOdd_half`
