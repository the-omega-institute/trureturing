# A rational Sturm test for unit-circle roots

## Abstract

A rational Sturm test for unit-circle roots

**Definition 1.1 (halfAnglePolynomial).**

Lean statement: `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.halfAnglePolynomial`

*Formalization.* `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.halfAnglePolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a rational polynomial P of natural degree d, L is the sum from k = 0 through d of the coefficient of X^k in P times (1 + X)^k (1 - X)^(d - k).

**Definition 1.2 (evenPart).**

Lean statement: `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.evenPart`

*Formalization.* `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.evenPart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each even k in the degree range of L, take its coefficient of X^k times (-1)^(k/2) on the same power X^k. Sum these terms to obtain F.

**Definition 1.3 (oddPart).**

Lean statement: `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.oddPart`

*Formalization.* `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.oddPart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each odd k in the degree range of L, take its coefficient of X^k times (-1)^floor(k/2) on the same power X^k. Sum these terms to obtain G.

**Definition 1.4 (halfAngleNorm).**

Lean statement: `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.halfAngleNorm`

*Formalization.* `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.halfAngleNorm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rational polynomial H is F squared plus G squared for the two parts of L. The parts satisfy L(it) = F(t) + iG(t) after extension of coefficients.

**Theorem 1.5 (halfAngleNorm eval zero).**

Lean statement: `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.halfAngleNorm_eval_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.halfAngleNorm_eval_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every P over the rationals, H(0) = P(1)^2.

**Theorem 1.6 (unitCircle root free iff).**

Lean statement: `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.unitCircle_root_free_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.unitCircle_root_free_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every rational P with P(1) nonzero, P has no complex root of norm one exactly when P(-1) is nonzero and the rational Sturm chain starting with H and H derivative has equal sign variations at both infinities. At positive infinity read leading coefficients. At negative infinity multiply each by (-1) to the natural degree of that chain member. For a real t, the half-angle map sends t to (1+it)/(1-it). It covers every unit point z except -1 via t = Im(z)/(1+Re(z)). Sturm–Tarski with test polynomial 1 counts each distinct real root of H once.

For the rational polynomial 1 + X, H is the constant 4 and both variations are zero. The separate evaluation at -1 detects the unit-circle root.

## References

- Truth anchor: `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.evenPart`
- Truth anchor: `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.halfAngleNorm`
- Truth anchor: `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.halfAngleNorm_eval_zero`
- Truth anchor: `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.halfAnglePolynomial`
- Truth anchor: `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.oddPart`
- Truth anchor: `D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.unitCircle_root_free_iff`
- Dependency: [D5/S3/Geometry/AlgebraicBoundary/TauCeti/Algebra/Polynomial/Sturm/Infinity](TauCeti/Algebra/Polynomial/Sturm/Infinity.md)
- Dependency: [D5/S3/Geometry/AlgebraicBoundary/TauCeti/FieldTheory/IsRealClosed/Real](TauCeti/FieldTheory/IsRealClosed/Real.md)
