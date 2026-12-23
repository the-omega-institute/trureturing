# Formal generating series for exact-maximum 1111 avoidance

## Abstract

Formal generating series for exact-maximum 1111 avoidance

**Theorem 1.1 (The fixed-grade coefficient).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101EGF.rankAvoiderCount_1111_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101EGF.rankAvoiderCount_1111_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

Write P(x) = x + x²/2 + x³/6. For every length n and exact maximum k the count is n! times the coefficient of xⁿ in P(x)ᵏ. Factorial normalization turns the binomial recurrence for minimum-block deletion into multiplication by P(x).

**Theorem 1.2 (The bivariate formal series).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101EGF.bivariateEGF_mul_denominator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101EGF.bivariateEGF_mul_denominator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

In the ring of formal series in u with coefficients in the formal series in x over the rationals, u marks exact maximum and x marks length exponentially. The series multiplied by 1 − uP(x) is one. The outer constant coefficient of that denominator is one.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101EGF.bivariateEGF_mul_denominator`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101EGF.rankAvoiderCount_1111_coeff`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song101Blocks](Song101Blocks.md)
