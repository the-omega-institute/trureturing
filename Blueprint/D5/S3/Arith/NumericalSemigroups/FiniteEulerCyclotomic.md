# Finite Euler support and cyclotomic factorization

## Abstract

A finite Euler ledger of a normalized integral polynomial gives an actual cyclotomic product.

**Theorem 1.1 (isCyclotomic_of_finite_euler_ledger).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic.isCyclotomic_of_finite_euler_ledger`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic.isCyclotomic_of_finite_euler_ledger` (`✓ std3`). ∎

*Citation.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

The forward implication of Ciolan et al., Proposition 2.4, follows from a denominator-clearing identity over ℤ[X]. Each normalized irreducible factor divides some X^j-1, whose factors are the cyclotomic polynomials at positive divisors of j. Evaluation at one excludes Φ₁. The constant coefficient one fixes the unit, and counting equal indices gives positive multiplicities.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic.isCyclotomic_of_finite_euler_ledger`
- Dependency: [D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors](IntegralEulerFactors.md)
- Dependency: [D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial](NumericalSemigroupPolynomial.md)
