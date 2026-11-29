# Polar Derivatives and Closed Half-Plane Root Enclosures

## Abstract

A polar root enclosure gives a direct polynomial real-zero criterion.

**Definition 1.1 (A polar expression with a real companion).**

$$\forall p\in \mathbb{R}[X], \forall q\in \mathbb{R}[X], \operatorname{E}(p, q) = \operatorname{pc}(p) - (X + i)\operatorname{pc}(q)$$

*Formalization.* `D5/S3/Weil/CayleyLaguerre/PolarDerivativeHalfPlane.polarCompanion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real polynomials p and q, write pc for coefficientwise complexification. The polynomial E is pc(p) minus (X+i)pc(q). For p of degree n greater than zero, q=p'/n gives the normalized classical polar derivative at -i. Arbitrary real multiples of p' are also allowed as companions.

**Theorem 1.2 (The closed half-plane criterion).**

$$\forall p\in \mathbb{R}[X], \forall q\in \mathbb{R}[X], (\forall z\in \mathbb{C}, \operatorname{eval}(\operatorname{E}(p, q), z) = 0 \Rightarrow 0 \le \operatorname{Im}(z)) \Rightarrow \operatorname{Hyperbolic}(p)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/CayleyLaguerre/PolarDerivativeHalfPlane.polar_companion_hyperbolic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Hyperbolic means that every complex zero of pc has zero imaginary part. The premise quantifies over all evaluation zeros of E, so it also excludes E being identically zero. There is no degree restriction, no simplicity assumption, and the real companion q is arbitrary.

For z in the open upper half-plane and a root w of E in the closed upper half-plane, the squared distance from conjugate(z) to w minus the squared distance from z to w is 4 Im(z) Im(w). Factorization with multiplicity therefore gives abs(E(z)) at most abs(E(conjugate(z))). The latter value is nonzero. Meanwhile abs(1+iz) is strictly less than abs(1-iz). The identity 2pc(z)=(1+iz)E(z)+(1-iz)conjugate(E(conjugate(z))) then excludes an upper-half-plane zero of pc. Real coefficients exclude a lower-half-plane zero by conjugation. Roots of E on the real boundary and repeated roots remain in scope.

This applies to every native Jensen polynomial J(gamma,d,n), including shift zero, by taking p to be that real polynomial. Choosing q to be a real multiple of its derivative gives the polar differential criterion. The argument is an elementary polynomial Hermite-Biehler mechanism. The non-strict version of that theorem is stated by Borcea and Branden in Polya-Schur master theorems for circular domains and their boundaries, section 3.1, Theorem 9 (https://annals.math.princeton.edu/2009/170-1/p14). No enclosure for the actual theta source, no explicit cosine secant classification, and no de Bruijn-Newman bound is asserted here.

## References

- Truth anchor: `D5/S3/Weil/CayleyLaguerre/PolarDerivativeHalfPlane.polarCompanion`
- Truth anchor: `D5/S3/Weil/CayleyLaguerre/PolarDerivativeHalfPlane.polar_companion_hyperbolic`
- Dependency: [D5/S3/Zeros/Jensen/JensenPolynomialObstruction](../../Zeros/Jensen/JensenPolynomialObstruction.md)
