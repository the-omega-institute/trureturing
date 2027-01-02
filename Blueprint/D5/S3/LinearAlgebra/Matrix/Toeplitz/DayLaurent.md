# Day expansion at the damping limit

## Abstract

Day expansion at the damping limit.

**Theorem 1.1 (Day expansion at the damping limit).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/Toeplitz/DayLaurent.dampedDet_day_sum`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/Toeplitz/DayLaurent.dampedDet_day_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Max A. Alekseyev, Dmitry I. Khomovsky (2026). *Dodgson Condensation and Vaporisation: Recurrences for Structured Determinants*. DOI: [10.48550/arXiv.2611.40011](https://doi.org/10.48550/arXiv.2611.40011). URL: <https://arxiv.org/abs/2611.40011v1>.

*Commentary.*

Taking the damping parameter to be one minus the power-series variable converts the damped Toeplitz determinant into a Laurent-series sum. Its bases have a nonzero constant factor and a unit normalized factor. Splitting indices into the two root clusters determines the pole order and the leading weight.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/Toeplitz/DayLaurent.dampedDet_day_sum`
- Dependency: [D5/S3/LinearAlgebra/Matrix/Toeplitz/EulerianSymbol](EulerianSymbol.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/Toeplitz/RootBranches](RootBranches.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/Toeplitz/SignedSelections](SignedSelections.md)
