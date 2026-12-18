# Power-series root branches

## Abstract

Power-series root branches.

**Theorem 1.1 (Power-series root branches).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/Toeplitz/RootBranches.existsUnique_eval_eq_zero_of_simple_root`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/Toeplitz/RootBranches.existsUnique_eval_eq_zero_of_simple_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Max A. Alekseyev, Dmitry I. Khomovsky (2026). *Dodgson Condensation and Vaporisation: Recurrences for Structured Determinants*. DOI: [10.48550/arXiv.2611.40011](https://doi.org/10.48550/arXiv.2611.40011). URL: <https://arxiv.org/abs/2611.40011v1>.

*Commentary.*

A simple root of the constant-coefficient polynomial lifts uniquely over the power-series ring when its derivative is a unit. Translating the root and reversing the resulting polynomial reduces this to the monic Hensel theorem. The branch construction applies it to the distant roots and to the rescaled near-root cluster.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/Toeplitz/RootBranches.existsUnique_eval_eq_zero_of_simple_root`
- Dependency: [D5/S3/LinearAlgebra/Matrix/Toeplitz/DistantRoots](DistantRoots.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/Toeplitz/EulerianSymbol](EulerianSymbol.md)
