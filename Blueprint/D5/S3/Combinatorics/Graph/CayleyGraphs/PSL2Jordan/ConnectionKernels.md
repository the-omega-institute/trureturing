# Symmetries of the connection set

## Abstract

Symmetries of the connection set

**Definition 1.1 (Source-row action sum).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.sourceRowActionSum`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.sourceRowActionSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a group acting on a set, a finite set C of group elements, and a coefficient field K, the source-row operator maps f to the function whose value at x is the sum of f(g · x) over g in C.

**Theorem 1.2 (Rotation of the three families).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.connection_rotate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.connection_rotate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an element h of a group, the rotation (g,k) ↦ (k⁻¹,k⁻¹g) preserves membership in the three-family connection set of h, including when the families coincide.

**Theorem 1.3 (Preservation of cyclic kernels).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.actKernel_sourceRow_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.actKernel_sourceRow_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a group acting on a set and a coefficient field, suppose the kernel is cyclic and diagonally invariant and the finite set of shifts is invariant under pair rotation. The source-row kernel sum is cyclic.

**Theorem 1.4 (Preservation of diagonal invariance).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.actKernel_sourceRow_diagonalInvariant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.actKernel_sourceRow_diagonalInvariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a group acting on a set and a coefficient field, suppose the kernel is diagonally invariant and the finite set of shifts is invariant under simultaneous conjugation. The source-row kernel sum is diagonally invariant.

**Theorem 1.5 (Reduction to one translation).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.triplePairing_actKernel_connection`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.triplePairing_actKernel_connection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a group acting on a finite set and a coefficient field, suppose both kernels are cyclic and diagonally invariant. If C is the finset of all three-family connections of h, the pairing with the source-row kernel sum is |C| times the pairing shifted by (h,h⁻¹). Each distinct connection contributes once.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.actKernel_sourceRow_cycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.actKernel_sourceRow_diagonalInvariant`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.connection_rotate`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.sourceRowActionSum`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.triplePairing_actKernel_connection`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction](KernelContraction.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42](../RazafimahatratraQuestion42.md)
