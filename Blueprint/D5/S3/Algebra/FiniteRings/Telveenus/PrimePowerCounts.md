# Cubic coefficient counts over prime powers

## Abstract

The residue weights and coefficient kernel size determine four local counts at every prime power.

**Theorem 1.1 (Unrestricted and zero-leading coefficient counts).**

Lean statement: `D5/S3/Algebra/FiniteRings/Telveenus/PrimePowerCounts.primePower_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/Telveenus/PrimePowerCounts.primePower_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a prime p and positive exponent e, let K be the coefficient reduction kernel size. The counts with cubic coefficient zero are K³ times their respective residue weights for permutation and completeness. Allowing any cubic coefficient multiplies the complete count by K and the permutation count by K, with a further factor of two at p = 3.

## References

- Truth anchor: `D5/S3/Algebra/FiniteRings/Telveenus/PrimePowerCounts.primePower_counts`
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/PolynomialCounts](PolynomialCounts.md)
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/RamifiedThree](RamifiedThree.md)
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/RamifiedTwo](RamifiedTwo.md)
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/Unramified](Unramified.md)
