# The Hilbert series and polynomial of a numerical semigroup

## Abstract

A finite gap formula gives the numerical semigroup polynomial and its Hilbert series.

**Definition 1.1 (hilbert).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.hilbert`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.hilbert` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

For any additive submonoid of ℕ, the coefficient at n is its membership indicator. This extends the Hilbert series used for numerical semigroups in equation (1) of Ciolan et al.

**Definition 1.2 (semigroupPolynomial).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.semigroupPolynomial`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.semigroupPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

For any additive submonoid and natural cutoff B, the finite gap formula is 1 + (X - 1) times the sum of X^n over the gaps below B. A conductor cutoff gives the full gap formula of equation (1).

**Theorem 1.3 (coe_semigroupPolynomial).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.coe_semigroupPolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.coe_semigroupPolynomial` (`✓ std3`). ∎

*Citation.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

When all n ≥ B belong to the submonoid, the finite gap formula equals (1 - X) times the Hilbert series in ℤ[[X]].

**Theorem 1.4 (constantCoeff_semigroupPolynomial).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.constantCoeff_semigroupPolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.constantCoeff_semigroupPolynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Equation (1) of Ciolan et al. gives the full gap polynomial of a numerical semigroup. Here the constant coefficient is one for every additive submonoid of ℕ and every cutoff B, since the submonoid contains zero and the gap monomials have positive degree.

**Theorem 1.5 (eval_one_semigroupPolynomial).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.eval_one_semigroupPolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.eval_one_semigroupPolynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Setting X = 1 in the finite gap formula gives one for any additive submonoid and cutoff. The conductor-cutoff specialization is the evaluation used in Ciolan et al., Proposition 2.3.

**Definition 1.6 (IsCyclotomic).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.IsCyclotomic`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.IsCyclotomic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

This polynomial predicate asserts a finite product of cyclotomic polynomials of positive index with positive natural multiplicities, including the empty product. For semigroup polynomials it expresses the conclusion of Ciolan et al., Proposition 2.4.

**Theorem 1.7 (factor_add).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.factor_add`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.factor_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Addition of ledger entries multiplies their Euler factors. At positive indices this is the formal binomial series addition law. At index zero every Euler factor is one by the coefficient formula.

**Theorem 1.8 (factor_neg_nat).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.factor_neg_nat`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.factor_neg_nat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

A ledger entry -a for a natural a at a positive index gives the ordinary power (1 - X^n)^a.

**Theorem 1.9 (factor_zero).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.factor_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.factor_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

A zero ledger entry gives the identity series at every index, including zero.

**Theorem 1.10 (expand_factor).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.expand_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.expand_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

For k>0, substituting X^k for X in a factor of index n gives the same ledger entry at index k n. For n=0, substitution preserves the identity series.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.IsCyclotomic`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.coe_semigroupPolynomial`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.constantCoeff_semigroupPolynomial`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.eval_one_semigroupPolynomial`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.expand_factor`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.factor_add`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.factor_neg_nat`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.factor_zero`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.hilbert`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.semigroupPolynomial`
- Dependency: [D5/S1/Recurrence/Witt/PrimitiveEulerLedger](../../../S1/Recurrence/Witt/PrimitiveEulerLedger.md)
