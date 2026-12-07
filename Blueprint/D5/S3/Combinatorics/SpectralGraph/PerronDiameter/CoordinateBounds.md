# Coordinate bounds for a finite distance kernel

## Abstract

Entry bounds and the triangle inequality control the coordinate sum of a nonnegative unit eigenvector.

**Theorem 1.1 (Lower bound for the squared coordinate sum).**

$$2 d S^{2} \geq (d + 1)n + d - 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/CoordinateBounds.sq_sum_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* William Dudarov, Noah Feinberg, Raymond Guo, Ansel Goh, Andrea Ottolini, Alicia Stepin, Raghavendra Tripathi, Joia Zhang (2023). *On the image of graph distance matrices*. DOI: [10.48550/arXiv.2307.04740](https://doi.org/10.48550/arXiv.2307.04740). URL: <https://arxiv.org/abs/2307.04740v1>.

*Commentary.*

Let D be a symmetric real kernel on n ≥ 2 indices with zero diagonal, the triangle inequality and off-diagonal entries in [1, d]. There is a pair of distinct indices, so the entry bounds give d ≥ 1. Let v be a nonnegative unit eigenvector with eigenvalue λ and coordinate sum S. The unit norm and nonnegativity imply S > 0. Summing the eigenvector equations by columns gives λS ≥ (n − 1)S, so λ ≥ n − 1 > 0.

For a fixed index i, sum the triangle inequality through i with weights vⱼvₖ. Symmetry and the eigenvector equation give λ = vᵀDv ≤ 2Sλvᵢ, hence 2Svᵢ ≥ 1. The zero diagonal and the upper entry bound give λvᵢ ≤ d(S − vᵢ), so Bvᵢ ≤ dS with B = n − 1 + d.

Each product (2Svᵢ − 1)(dS − Bvᵢ) is nonnegative. Its sum is S(2dS² − ((d + 1)n + d − 1)), using Σᵢvᵢ = S and Σᵢvᵢ² = 1. Cancel S to obtain 2dS² ≥ (d + 1)n + d − 1.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/CoordinateBounds.sq_sum_lower_bound`
