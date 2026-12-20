# Dimension and special-fiber incidence for degree Rees components

## Abstract

Minimal degree Rees components have full dimension under a common-dimension hypothesis and meet the special fiber.

**Theorem 1.1 (Full dimension and incidence of every minimal Rees component).**

Lean statement: `D5/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesComponents.minimalPrime_degreeRees_fullDimension_incidence`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesComponents.minimalPrime_degreeRees_fullDimension_incidence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let k be a field, S a finite-type commutative k-algebra, and I an ideal of S[X]. Write T for S[X]/I and D for its degree Rees ring with parameter t. Suppose every quotient T/b for a minimal prime b of T has dimension r. For every minimal prime P of D, the dimension of D/P equals r + 1 and the dimension of D. There is a prime Q minimal over the parameter ideal (t) with P contained in Q.

The Laurent classification expresses P as the contraction of the extension of a minimal prime b of T to T[t, t⁻¹]. Quotienting the Laurent ring by that extension gives a common principal localization of D/P and T[t]/bT[t]. The inverted elements are the classes of the Rees parameter and of the polynomial variable. Both classes are nonzero. Since both quotients are affine domains, their dimensions equal the dimension of the common localization. The polynomial quotient is isomorphic to (T/b)[t], whose dimension is r + 1.

Every finite strict prime chain of D lies above a minimal prime contained in its first prime. The quotient by that minimal prime carries a strict chain of the same length, so the dimension of D is at most r + 1. The quotient map to D/P gives the reverse bound.

The constant-coefficient map modulo b annihilates P because every coefficient of a polynomial in the Laurent extension belongs to b. It therefore descends to a map from D/P to the domain T/b and sends the parameter to zero. The parameter is a nonunit in D/P. It is regular in D because multiplication by the variable in T[t] is injective. The full-dimensional special-fiber incidence theorem now gives Q for the actual parameter ideal.

This gives the minimal-component incidence step in Question 2.18 of Cummings and Da Silva. <https://arxiv.org/html/2612.22507v1#S2.E18>

## References

- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesComponents.minimalPrime_degreeRees_fullDimension_incidence`
- Dependency: [D5/S3/Algebra/CommutativeAlgebra/AffineDomainLocalizationDimension](AffineDomainLocalizationDimension.md)
- Dependency: [D5/S3/Algebra/CommutativeAlgebra/FullDimensionSpecialFiberIncidence](FullDimensionSpecialFiberIncidence.md)
- Dependency: [D5/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesMinimalPrimes](PolynomialDegreeReesMinimalPrimes.md)
