# Algebra of integral Euler factors

## Abstract

Integral Euler factors respect addition of exponents and power substitution.

**Theorem 1.1 (factor_add).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.factor_add`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.factor_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

At a positive index, addition of ledger entries multiplies the factors by the formal binomial series addition law. The ledger entry has the opposite sign from the exponent of 1 - X^n.

**Theorem 1.2 (factor_neg_nat).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.factor_neg_nat`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.factor_neg_nat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

A ledger entry -a for a natural a at a positive index gives the ordinary power (1 - X^n)^a.

**Theorem 1.3 (factor_zero).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.factor_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.factor_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

A zero ledger entry gives the identity series.

**Theorem 1.4 (expand_factor).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.expand_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.expand_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Substituting X^k for X in a factor of positive index n gives the same ledger entry at index k n, for k>0.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.expand_factor`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.factor_add`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.factor_neg_nat`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.factor_zero`
- Dependency: [D5/S1/Recurrence/Witt/PrimitiveEulerLedger](../../../S1/Recurrence/Witt/PrimitiveEulerLedger.md)
