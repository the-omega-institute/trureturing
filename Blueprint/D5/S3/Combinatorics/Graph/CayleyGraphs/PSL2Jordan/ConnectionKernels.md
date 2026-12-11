# Symmetries of the connection set

## Abstract

Symmetries of the connection set

**Theorem 1.1 (Rotation of the three families).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.connection_rotate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.connection_rotate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map on pairs induced by cycling the triple coordinates permutes the three families. It respects ordinary set membership even when the families coincide.

**Theorem 1.2 (Preservation of cyclic kernels).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.actKernel_sourceRow_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.actKernel_sourceRow_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cyclic rotation of the output is a reindexing of the source-row sum, using diagonal invariance under the common shift.

**Theorem 1.3 (Preservation of diagonal invariance).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.actKernel_sourceRow_diagonalInvariant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.actKernel_sourceRow_diagonalInvariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugation by a common element permutes the connection set, so the sum preserves diagonal invariance.

**Theorem 1.4 (Reduction to one translation).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.triplePairing_actKernel_connection`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.triplePairing_actKernel_connection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For cyclic and diagonally invariant kernels the three families give the same pairing as the pair (h,h⁻¹). Each distinct element contributes that pairing once.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.actKernel_sourceRow_cycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.actKernel_sourceRow_diagonalInvariant`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.connection_rotate`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.triplePairing_actKernel_connection`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction](KernelContraction.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42](../RazafimahatratraQuestion42.md)
