# The S105 record comparison

## Abstract

The S105 record comparison.

**Theorem 1.1 (S105 and left-to-right minima).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/GaoS105Comparison.occ_s105`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/GaoS105Comparison.occ_s105` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

For every permutation of size n, the increasing S105 mask counts n minus the number of left-to-right minima. A right endpoint with an earlier smaller entry determines a unique occurrence by selecting the rightmost such earlier entry.

**Theorem 1.2 (S105 coefficients).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/GaoS105Comparison.gaoCoefficient_s105`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/GaoS105Comparison.gaoCoefficient_s105` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

For each size n and count k, the recurrence coefficient at S105 vanishes at size zero and otherwise counts the separable permutations whose size minus left-to-right-minimum count equals k.

## References

- Truth anchor: `D5/S3/Combinatorics/MeshPattern/GaoS105Comparison.gaoCoefficient_s105`
- Truth anchor: `D5/S3/Combinatorics/MeshPattern/GaoS105Comparison.occ_s105`
- Dependency: [D5/S3/Combinatorics/MeshPattern/GaoDistributions](GaoDistributions.md)
