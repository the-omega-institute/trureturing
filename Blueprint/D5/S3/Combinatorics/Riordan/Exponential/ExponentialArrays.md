# Exponential multiple Riordan matrices

## Abstract

Cyclic exponential generating columns and their common-substitution coordinates.

**Definition 1.1 (The raw matrix carrier).**

Lean statement: `D5/S3/Combinatorics/Riordan/Exponential/ExponentialArrays.ExponentialRaw`

*Formalization.* `D5/S3/Combinatorics/Riordan/Exponential/ExponentialArrays.ExponentialRaw` (`✓ std3`).

*Citation.* Tian-Xiao He (2026). *Exponential Double and Multiple Riordan Arrays as Fiber Products*. DOI: [10.48550/arXiv.2611.17748](https://doi.org/10.48550/arXiv.2611.17748). URL: <https://arxiv.org/abs/2611.17748v1>.

*Commentary.*

The carrier is the set of matrices produced by the cyclic column formula of equation (22). Write g(t) = G(t^ℓ), and write each cyclic factor as t times a unit series in t^ℓ. Multiplication on entries is the ordinary matrix product with the sum cut off at the row index.

**Definition 1.2 (The coordinate isomorphism).**

Lean statement: `D5/S3/Combinatorics/Riordan/Exponential/ExponentialArrays.coordinatesEquiv`

*Formalization.* `D5/S3/Combinatorics/Riordan/Exponential/ExponentialArrays.coordinatesEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tian-Xiao He (2026). *Exponential Double and Multiple Riordan Arrays as Fiber Products*. DOI: [10.48550/arXiv.2611.17748](https://doi.org/10.48550/arXiv.2611.17748). URL: <https://arxiv.org/abs/2611.17748v1>.

*Acknowledgement.* Tian-Xiao He (2026). *Exponential Multiple Riordan Arrays*. DOI: [10.48550/arXiv.2611.15801](https://doi.org/10.48550/arXiv.2611.15801). URL: <https://arxiv.org/abs/2611.15801v1>.

*Commentary.*

An array splits into residue blocks with weights (ℓn+r)!. The multiplier is the normalized zeroth column in each block. In residue zero, dividing the normalized first column by the zeroth recovers the common substitution.

Consecutive multiplier ratios recover the first ℓ−1 cyclic factors. The remaining factor uses the quotient of the common substitution by X and the ratio of the first and last multipliers. This constructs cyclic symbols for every coordinate tuple, and the weighted column product transports their group law.

## References

- Truth anchor: `D5/S3/Combinatorics/Riordan/Exponential/ExponentialArrays.ExponentialRaw`
- Truth anchor: `D5/S3/Combinatorics/Riordan/Exponential/ExponentialArrays.coordinatesEquiv`
- Dependency: [D5/S3/Combinatorics/Riordan/Exponential/Coordinates](Coordinates.md)
- Dependency: [D5/S3/Combinatorics/Riordan/Exponential/WeightedColumns](WeightedColumns.md)
