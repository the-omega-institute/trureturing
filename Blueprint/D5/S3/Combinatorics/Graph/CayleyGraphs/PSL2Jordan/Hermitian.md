# The Hermitian residue class

## Abstract

The Hermitian residue class

**Theorem 1.1 (Inverse-closed connections).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_isHermitian`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_isHermitian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q congruent to 1 modulo 4, a square root of −1 gives a determinant-one diagonal matrix conjugating the defining transvection to its inverse. Inverse-closure exchanges the source and target indices of the real adjacency.

**Theorem 1.2 (Unitary diagonalization).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_diagonalizable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_diagonalizable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q congruent to 1 modulo 4 the exact Cayley adjacency is unitarily diagonalizable over the complex numbers with real eigenvalues. The conditional premise in Question 4.2 applies to the other odd residue class.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_diagonalizable`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_isHermitian`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction](ProjectiveAction.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices](SourceMatrices.md)
