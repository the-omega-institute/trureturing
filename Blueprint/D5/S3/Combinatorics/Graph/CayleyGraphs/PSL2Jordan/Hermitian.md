# The Hermitian residue class

## Abstract

The Hermitian residue class

**Theorem 1.1 (Inverse-closed connections).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_isHermitian`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_isHermitian` (`✓ std3`). ∎

*Citation.* Andriaherimanana Sarobidy Razafimahatratra (2026). *An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*. DOI: [10.48550/arXiv.2612.10138](https://doi.org/10.48550/arXiv.2612.10138). URL: <https://arxiv.org/abs/2612.10138v1>.

*Commentary.*

Proposition 2.2 gives inverse closure for a finite field F of cardinality q ≡ 1 mod 4. The formal proof uses a square root of −1 to construct a determinant-one diagonal matrix conjugating the defining transvection to its inverse. Inverse closure exchanges source and target, making the complex Section 2 adjacency matrix Hermitian.

**Theorem 1.2 (Unitary diagonalization).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_diagonalizable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_diagonalizable` (`✓ std3`). ∎

*Citation.* Andriaherimanana Sarobidy Razafimahatratra (2026). *An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*. DOI: [10.48550/arXiv.2612.10138](https://doi.org/10.48550/arXiv.2612.10138). URL: <https://arxiv.org/abs/2612.10138v1>.

*Commentary.*

The paper states diagonalizability for q ≡ 1 mod 4 as a consequence of Proposition 2.2. Mathlib's Hermitian spectral theorem gives the formal unitary diagonalization over ℂ with real diagonal entries.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_diagonalizable`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.adjacency_isHermitian`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction](ProjectiveAction.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices](SourceMatrices.md)
