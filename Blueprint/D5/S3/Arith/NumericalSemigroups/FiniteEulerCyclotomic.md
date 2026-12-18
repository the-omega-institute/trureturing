# Finite Euler support and cyclotomic factorization

## Abstract

A finite Euler ledger gives an actual cyclotomic product for an integral polynomial with nonzero evaluation at one.

**Theorem 1.1 (exists_cyclotomic_factorization_of_finite_euler_ledger).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic.exists_cyclotomic_factorization_of_finite_euler_ledger`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic.exists_cyclotomic_factorization_of_finite_euler_ledger` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

When the ledger entry c_i vanishes for all i≥N, denominator clearing uses binomials X^(i+1)−1 with i<N. Each cyclotomic factor has index d dividing one of these i+1. Evaluation at one excludes index one, giving 1<d≤N. The represented constant coefficient fixes the unit.

**Theorem 1.2 (isCyclotomic_of_finite_euler_ledger).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic.isCyclotomic_of_finite_euler_ledger`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic.isCyclotomic_of_finite_euler_ledger` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Ciolan et al., Proposition 2.4, treats numerical-semigroup polynomials. The bounded factorization above gives the finite-support implication for any represented integral polynomial with nonzero evaluation at one. The constant coefficient supplied by the representation fixes the unit.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic.exists_cyclotomic_factorization_of_finite_euler_ledger`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic.isCyclotomic_of_finite_euler_ledger`
- Dependency: [D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial](NumericalSemigroupPolynomial.md)
