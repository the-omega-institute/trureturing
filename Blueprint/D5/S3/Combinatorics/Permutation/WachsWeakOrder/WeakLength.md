# Inversion inclusion and left weak comparison

## Abstract

Inversion inclusion and left weak comparison

**Theorem 1.1 (Length of the relative permutation).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/WeakLength.inversionLength_comp_symm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/WeakLength.inversionLength_comp_symm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

Its inversions correspond bijectively to unordered position pairs on which the inputs disagree. Order the pair by its values in the first permutation to obtain a position pair of the relative permutation.

**Theorem 1.2 (The left weak length criterion).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/WeakLength.leftWeakLE_iff_length`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/WeakLength.leftWeakLE_iff_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

The symmetric-difference count gives length additivity exactly when the first inversion set is contained in the second. The relative permutation multiplies the first on the left.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/WeakLength.inversionLength_comp_symm`
- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/WeakLength.leftWeakLE_iff_length`
- Dependency: [D5/S3/Combinatorics/Permutation/WachsWeakOrder/Blocks](Blocks.md)
