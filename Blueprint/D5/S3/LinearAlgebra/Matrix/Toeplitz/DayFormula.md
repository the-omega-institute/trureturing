# Day's rational-symbol determinant formula

## Abstract

Day's rational-symbol determinant formula.

**Theorem 1.1 (Day's rational-symbol determinant formula).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/Toeplitz/DayFormula.det_balanced_split_poles`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/Toeplitz/DayFormula.det_balanced_split_poles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Max A. Alekseyev, Dmitry I. Khomovsky (2026). *Dodgson Condensation and Vaporisation: Recurrences for Structured Determinants*. DOI: [10.48550/arXiv.2611.40011](https://doi.org/10.48550/arXiv.2611.40011). URL: <https://arxiv.org/abs/2611.40011v1>.

*Commentary.*

In the balanced case the two pole polynomials have equal degree. The determinant is a sum over selections of numerator roots with product bases. The denominator contains the cross differences of selected and unselected roots and the factor from the pole resultant. The coefficient-space proof permits repeated poles.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/Toeplitz/DayFormula.det_balanced_split_poles`
- Dependency: [D5/S3/LinearAlgebra/Matrix/Toeplitz/CoefficientAlgebra](CoefficientAlgebra.md)
