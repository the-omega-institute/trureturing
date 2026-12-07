# Partial transpose of separable matrices

## Abstract

Positivity of the second-factor partial transpose on the finite separable cone.

**Theorem 1.1 (Separable matrices have positive partial transpose).**

Lean statement: `D5/S3/Quantum/Entanglement/AbsolutePPT/SeparablePartialTranspose.separableCone_partialTranspose_posSemidef`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/AbsolutePPT/SeparablePartialTranspose.separableCone_partialTranspose_posSemidef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Asher Peres (1996). *Separability Criterion for Density Matrices*. DOI: [10.1103/PhysRevLett.77.1413](https://doi.org/10.1103/PhysRevLett.77.1413). URL: <https://arxiv.org/abs/quant-ph/9604005v2>.

*Commentary.*

In any finite local dimensions, transposing the second factor sends each Kronecker product of two positive semidefinite complex matrices to the product of the first matrix and the transpose of the second. Transpose preserves positive semidefiniteness, and finite sums preserve it as well. The proof uses the separable cone with arbitrary trace. Peres gives the first-factor version for density matrices in equations (1)–(3) and (6).

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/AbsolutePPT/SeparablePartialTranspose.separableCone_partialTranspose_posSemidef`
- Dependency: [D5/S3/Quantum/Entanglement/AbsolutePPT/Bipartite](Bipartite.md)
- Dependency: [D5/S3/Resource/CompositeCones](../../../Resource/CompositeCones.md)
