# Literal parity reduction under a simultaneous double transposition

## Abstract

Literal parity reduction under a simultaneous double transposition

**Theorem 1.1 (The raw symmetry fixes each 4-by-4 site Gram to a four-entry form).**

Lean statement: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_site_symmetry`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_site_symmetry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the actual permutation of the four site labels. Individual sector matrices need not commute with one another.

**Theorem 1.2 (A nonzero vector proportional to its swap has swap factor 1 or −1).**

Lean statement: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_kernel_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_kernel_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Swap invariance preserves the kernel of a matrix. When the kernel is one-dimensional, this gives the proportionality for every nonzero kernel vector. Applying the swap twice forces the square of the proportionality factor to be one.

**Theorem 1.3 (Two orthogonal kernels give complementary line-supported blocks of rank at most one).**

Lean statement: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.even_block_parameters`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.even_block_parameters` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two real symmetric blocks act by their traces along complementary unit lines and vanish on their respective kernel lines. A nonzero trace gives rank one, and a zero trace gives the zero block. The third block is fixed when the three blocks sum to three times the identity.

**Theorem 1.4 (With block sum three times the identity, the two contractions with a determinant-zero block depend only on its trace).**

Lean statement: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.aggregate_contraction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.aggregate_contraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three symmetric blocks sum to three times the identity. When the last block has determinant zero and trace ν, its contractions with the first two sum to ν(3−ν).

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_kernel_sign`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_site_symmetry`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.aggregate_contraction`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.even_block_parameters`
