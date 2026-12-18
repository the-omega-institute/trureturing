# Literal parity reduction under a simultaneous double transposition

## Abstract

Literal parity reduction under a simultaneous double transposition

**Theorem 1.1 (The raw symmetry fixes each 4-by-4 site Gram to a four-entry form).**

Lean statement: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_site_symmetry`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_site_symmetry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the actual permutation of the four site labels. Individual sector matrices need not commute with one another.

**Theorem 1.2 (A unique kernel uses one of the two actual parity signs).**

Lean statement: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_kernel_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_kernel_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual swap sends a kernel into the same kernel. Applying it twice then forces the eigenvalue sign.

**Theorem 1.3 (Two orthogonal kernels yield complementary rank-one blocks).**

Lean statement: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.even_block_parameters`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.even_block_parameters` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When two actual orthogonal kernels lie in the same parity plane, their live blocks are the trace times their complementary lines, and the third even block is fixed by the physical sum.

**Theorem 1.4 (Two physical caps share an orientation-free trace term).**

Lean statement: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.aggregate_contraction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.aggregate_contraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rank-one odd block eliminates its shear from the summed overlap and leaves its trace times three minus that trace. The complete box exclusion and transfer to the physical rank-two Bell interface are written and independently replayed, not a native Lean endpoint of this module.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_kernel_sign`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.actual_site_symmetry`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.aggregate_contraction`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.even_block_parameters`
