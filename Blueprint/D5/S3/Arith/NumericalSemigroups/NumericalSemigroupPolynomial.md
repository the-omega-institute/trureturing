# The Hilbert series and polynomial of a numerical semigroup

## Abstract

A finite gap formula gives the numerical semigroup polynomial and its Hilbert series.

**Definition 1.1 (hilbert).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.hilbert`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.hilbert` (`✓ std3`).

*Citation.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

The coefficient at n is one for a member of the additive submonoid and zero otherwise.

**Definition 1.2 (semigroupPolynomial).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.semigroupPolynomial`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.semigroupPolynomial` (`✓ std3`).

*Citation.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

The finite gap formula is 1 + (X - 1) times the sum of X^n over the gaps below B.

**Theorem 1.3 (coe_semigroupPolynomial).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.coe_semigroupPolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.coe_semigroupPolynomial` (`✓ std3`). ∎

*Citation.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

When all n ≥ B belong to the submonoid, the finite gap formula equals (1 - X) times the Hilbert series in ℤ[[X]].

**Theorem 1.4 (constantCoeff_semigroupPolynomial).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.constantCoeff_semigroupPolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.constantCoeff_semigroupPolynomial` (`✓ std3`). ∎

*Citation.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

For every additive submonoid of ℕ and every cutoff B, the finite gap polynomial has constant coefficient one. Zero belongs to the submonoid, so every monomial in the gap sum has positive degree.

**Theorem 1.5 (eval_one_semigroupPolynomial).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.eval_one_semigroupPolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.eval_one_semigroupPolynomial` (`✓ std3`). ∎

*Citation.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Setting X = 1 in the finite gap formula gives one.

**Definition 1.6 (IsCyclotomic).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.IsCyclotomic`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.IsCyclotomic` (`✓ std3`).

*Citation.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

An integral polynomial is a finite product of cyclotomic polynomials of positive index with positive natural multiplicities. The empty product is allowed.

**Theorem 1.7 (factor_add).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.factor_add`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.factor_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

At a positive index, addition of ledger entries multiplies the factors by the formal binomial series addition law. The ledger entry has the opposite sign from the exponent of 1 - X^n.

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

A zero ledger entry gives the identity series.

**Theorem 1.10 (expand_factor).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.expand_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.expand_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Substituting X^k for X in a factor of positive index n gives the same ledger entry at index k n, for k>0.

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
