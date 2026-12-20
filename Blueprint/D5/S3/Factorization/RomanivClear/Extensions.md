# Preserving the obstruction under polynomial localization

## Abstract

Prime and monic polynomial localizations preserve a comaximal obstruction to unit multipliers.

**Definition 1.1 (Obstructing pair).**

Lean statement: `D5/S3/Factorization/RomanivClear/Extensions.Obstruction`

*Formalization.* `D5/S3/Factorization/RomanivClear/Extensions.Obstruction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Both entries a and b are nonunits and admit a Bézout relation. For every unit u, the element a + bu is a nonunit.

**Theorem 1.2 (A polynomial obstruction).**

Lean statement: `D5/S3/Factorization/RomanivClear/Extensions.polynomial_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/RomanivClear/Extensions.polynomial_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Over any commutative domain the variable X and X² + 1 are comaximal nonunits. Units in the polynomial ring are constants. The coefficient of X² prevents an equation X + (X² + 1)U = V between polynomial units.

**Definition 1.3 (The constant-polynomial map).**

Lean statement: `D5/S3/Factorization/RomanivClear/Extensions.intoAway`

*Formalization.* `D5/S3/Factorization/RomanivClear/Extensions.intoAway` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Send a scalar to its constant polynomial, then to the localization at the powers of P.

**Theorem 1.4 (The localization embedding).**

Lean statement: `D5/S3/Factorization/RomanivClear/Extensions.intoAway_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/RomanivClear/Extensions.intoAway_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Over a domain, the powers of a nonzero polynomial are nonzero divisors. The localization map and the constant-polynomial map are both injective.

**Theorem 1.5 (Localization at a prime polynomial).**

Lean statement: `D5/S3/Factorization/RomanivClear/Extensions.primeAway`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/RomanivClear/Extensions.primeAway` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Let P be prime of positive degree in the polynomial ring over a commutative domain. A numerator of a unit in the localization divides a power of P and is associated to a power of P. A constant with this property is a unit in the coefficient ring.

Clearing denominators in an equation a + bU = V for localized units U and V gives a sum of three scalar multiples of powers of P. Substitution of P into a polynomial is injective by the degree-of-composition formula. Thus the three terms can be compared as monomials in an independent indeterminate. Equal exponents give an old unitizer. Any unequal pattern leaves an isolated nonzero coefficient or forces b to divide a, contradicting the comaximal nonunit condition.

**Theorem 1.6 (Localization at a monic polynomial).**

Lean statement: `D5/S3/Factorization/RomanivClear/Extensions.monicAway`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/RomanivClear/Extensions.monicAway` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Let P be monic in the polynomial ring over a commutative domain. A divisor of a power of P has unit leading coefficient, so a constant that becomes a unit was a unit already.

Clearing denominators in an equation a + bU = V gives an equality of three polynomials with leading coefficients a, bu and v for coefficient-ring units u and v. At the largest degree, a unique term cannot cancel. A tie of two gives a unit a, a unit b, or divisibility of a by b. Comaximality rules out the divisibility case. A tie of all three gives the old forbidden equation a + bu = v.

## References

- Truth anchor: `D5/S3/Factorization/RomanivClear/Extensions.Obstruction`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Extensions.intoAway`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Extensions.intoAway_injective`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Extensions.monicAway`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Extensions.polynomial_obstruction`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Extensions.primeAway`
