# Real symmetric eigenvalue perturbation

## Abstract

An entrywise perturbation bound for ordered eigenvalues of real symmetric matrices.

**Theorem 1.1 (Hermitian complexification).**

Lean statement: `D5/S3/SpectralTopology/RealSymmetricEigenvaluePerturbation.complexReindex_hermitian`

*Proof.* Machine-checked in Lean as `D5/S3/SpectralTopology/RealSymmetricEigenvaluePerturbation.complexReindex_hermitian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reindex a real symmetric matrix along an equivalence with Fin n and cast its entries to ℂ. The resulting matrix is Hermitian.

Let A and Â be real symmetric matrices on a finite index type with decidable equality and an equivalence with Fin n. If |Âᵢⱼ − Aᵢⱼ| ≤ ε for every entry, then their eigenvalues at each matching rank k in decreasing order differ by at most nε. The proof applies the Hermitian entrywise bound after showing that complexification preserves the ordered eigenvalues.

## References

- Truth anchor: `D5/S3/SpectralTopology/RealSymmetricEigenvaluePerturbation.complexReindex_hermitian`
- Dependency: [D5/S3/SpectralTopology/HermitianEigenvaluePerturbation](HermitianEigenvaluePerturbation.md)
