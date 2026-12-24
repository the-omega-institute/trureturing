# Chinese remainder formula for exact cubic permutation counts

## Abstract

The exact cubic permutation count is the difference of two products of prime-power counts.

**Theorem 1.1 (Exact degree three from prime-power coefficient counts).**

Lean statement: `D5/S3/Algebra/FiniteRings/Telveenus/PolynomialCounts.cubic_permutation_crt_card`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/Telveenus/PolynomialCounts.cubic_permutation_crt_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonzero modulus, count the formal polynomials of degree three whose evaluation is bijective on the quadratic algebra. Multiply the unrestricted coefficient-vector counts over the prime-power factors, then subtract the product of the counts with zero cubic coefficient. A global cubic coefficient is zero exactly when it vanishes in every factor.

## References

- Truth anchor: `D5/S3/Algebra/FiniteRings/Telveenus/PolynomialCounts.cubic_permutation_crt_card`
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/LocalCubic](LocalCubic.md)
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/Quadratic](Quadratic.md)
