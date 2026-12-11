# The Hermitian residue class

## Abstract

The Hermitian residue class

**Theorem 1.1 (Inverse-closed connections).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_isHermitian`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_isHermitian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F of cardinality q ≡ 1 mod 4, the complex Section 2 adjacency matrix is Hermitian. A square root of −1 gives a determinant-one diagonal matrix conjugating the defining transvection to its inverse, so inverse-closure exchanges source and target.

**Theorem 1.2 (Unitary diagonalization).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_diagonalizable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_diagonalizable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F of cardinality q ≡ 1 mod 4, the complex Section 2 adjacency matrix has a unitary diagonalization with real diagonal entries.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_diagonalizable`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_isHermitian`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction](ProjectiveAction.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices](SourceMatrices.md)
