# The Analytic Central-Charge-48 Character

## Abstract

An analytic solution to the c = 48 fourth-order MLDE

**Theorem 1.1 (The numerator satisfies the weight-24 equation).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48SerreSolution.numerator_solves_mlde`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48SerreSolution.numerator_solves_mlde` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The numerator E₄⁶ − 1488 E₄³Δ + 159769 Δ² is annihilated on the upper half-plane by the weight-24 shift of the fourth-order equation of Tuite and Van (arXiv:1401.5229v1, Section 6, ℓ = 3). The normalized coefficients on the fourth, second, first and zeroth Serre iterates are 27737, −3275071 E₄/36, 27049703 E₆/216 and −56448 E₄².

The Ramanujan identities compute the successive Serre derivatives. The resulting polynomial has the factor E₄³ − E₆² − 1728 Δ, which vanishes identically.

**Theorem 1.2 (The quotient satisfies the weight-zero equation).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48SerreSolution.character_solves_mlde`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48SerreSolution.character_solves_mlde` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quotient of the numerator by Δ² satisfies the weight-zero equation on the upper half-plane. The weight-24 Serre derivative of Δ² vanishes. The product rule carries multiplication by Δ² through all four iterates, and Δ² is everywhere nonzero on the upper half-plane.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48SerreSolution.character_solves_mlde`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48SerreSolution.numerator_solves_mlde`
