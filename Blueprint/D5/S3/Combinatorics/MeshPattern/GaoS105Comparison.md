# The S105 record comparison

## Abstract

The S105 record comparison.

**Theorem 1.1 (S105 and left-to-right minima).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/GaoS105Comparison.occ_s105`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/GaoS105Comparison.occ_s105` (`✓ std3`). ∎

*Citation.* Akyedeli Galehenbek, Alice L. L. Gao, Sergey Kitaev, Ya-Xing Li, Yun Li, Amirzhan Zhanseitov (2026). *Distributions of mesh patterns of short lengths on 132-avoiding permutations*. DOI: [10.48550/arXiv.2612.02532](https://doi.org/10.48550/arXiv.2612.02532). URL: <https://arxiv.org/abs/2612.02532v2>.

*Commentary.*

Galehenbek et al., Theorem 3.1(iv), give the identity on nonempty permutations and credit Gao, Kitaev, Li and Zhanseitov's alternating-permutation preprint. In Lean the identity holds for every permutation of size n, including size zero. The increasing S105 mask counts n minus the number of left-to-right minima. Each right endpoint with an earlier smaller entry gives a unique occurrence by taking the rightmost such entry.

For all natural sizes n and counts k, the S105 recurrence coefficient is zero at size zero. At positive size it counts the separable permutations for which n minus the left-to-right-minimum count equals k. This substitutes the pointwise identity into the uniform coefficient theorem. If G(x,t) marks left-to-right minima on positive-size separable permutations, the record series in Chen–Kitaev–Zhang, Theorem 5, gives the S105 series G(xt,t⁻¹). The exponent of t for a size-n permutation with r minima is n − r.

## References

- Truth anchor: `D5/S3/Combinatorics/MeshPattern/GaoS105Comparison.occ_s105`
- Dependency: [D5/S3/Combinatorics/MeshPattern/GaoDistributions](GaoDistributions.md)
