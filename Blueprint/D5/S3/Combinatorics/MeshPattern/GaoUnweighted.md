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

For each mask, let S be the integer formal power series whose coefficient at size n is the sum above. Its constant term is zero and its coefficient at n + 1 is the large Schröder number at index n. Thus S = X L, where L is the large Schröder series with coefficients cast to the integers. Substitution into Mathlib's equation L = 1 + X L + X L² gives S² + (X − 1) S + X = 0. The zero constant term selects (1 − X − √(1 − 6X + X²))/2 with the square root of constant term one.

## References

- Truth anchor: `D5/S3/Combinatorics/MeshPattern/GaoUnweighted.unweighted_coefficient`
- Dependency: [D5/S3/Combinatorics/MeshPattern/GaoDistributions](GaoDistributions.md)
