# Unweighted separable mesh distributions

## Abstract

Unweighted separable mesh distributions.

**Theorem 1.1 (Recovering the large Schroeder numbers).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/GaoUnweighted.unweighted_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/GaoUnweighted.unweighted_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

For every mask and every natural size n, summing the recurrence over counts from zero through n squared gives zero at size zero and the large Schroeder number indexed by n minus one at positive sizes.

**Theorem 1.2 (The unweighted quadratic).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/GaoUnweighted.unweighted_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/GaoUnweighted.unweighted_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

For every mask, its unweighted series S in integer formal power series satisfies S squared plus (X minus one) times S plus X equals zero. The zero constant term selects the series (1 minus X minus the square root of 1 minus 6X plus X squared) divided by two.

## References

- Truth anchor: `D5/S3/Combinatorics/MeshPattern/GaoUnweighted.unweighted_coefficient`
- Truth anchor: `D5/S3/Combinatorics/MeshPattern/GaoUnweighted.unweighted_quadratic`
- Dependency: [D5/S3/Combinatorics/MeshPattern/GaoDistributions](GaoDistributions.md)
