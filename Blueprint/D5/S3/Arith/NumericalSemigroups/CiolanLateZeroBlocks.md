# Degree-length late zero blocks imply cyclotomicity

## Abstract

Arbitrarily late degree-length zero blocks imply cyclotomic factorization for numerical semigroups.

**Definition 1.1 (eulerExponent).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.eulerExponent`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.eulerExponent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

The exponent of 1-X^n for n>0 is the opposite of ledger entry n-1.

**Theorem 1.2 (polynomial_exponent_eq_zero_of_late_zero_blocks).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.polynomial_exponent_eq_zero_of_late_zero_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.polynomial_exponent_eq_zero_of_late_zero_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

The Euler representation at cutoff zero forces the polynomial’s constant coefficient to be one. Factor the resulting monic reverse over ℂ retaining all root multiplicities. The negative formal logarithmic derivative identifies the inverse-root moments with the Euler ghosts. The r distinct inverse roots have positive multiplicities summing to the degree d. Thus r≤d, and truncating each degree-length block to its first r entries supplies the hypothesis of the distinct-mode theorem. The full multiplicity d gives e_n=0 for n>4d².

**Theorem 1.3 (cyclotomic_of_late_zero_blocks).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_late_zero_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_late_zero_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

For an additive submonoid and a cutoff, let d be the degree of the finite-gap polynomial. If there are d consecutive zero exponents beyond every bound, this polynomial equals a finite product of positive integral powers of cyclotomic polynomials. A conductor cutoff gives the semigroup polynomial. This includes the degree-zero polynomial one and its empty product. Finite support implies late blocks of every fixed length. Priority for the precise degree-length criterion remains open.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_late_zero_blocks`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.eulerExponent`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.polynomial_exponent_eq_zero_of_late_zero_blocks`
- Dependency: [D5/S1/Recurrence/Witt/HannaDiagonalGhostPowerIntegrality](../../../S1/Recurrence/Witt/HannaDiagonalGhostPowerIntegrality.md)
- Dependency: [D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic](FiniteEulerCyclotomic.md)
- Dependency: [D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks](LateEulerZeroBlocks.md)
- Narrative reference: [D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial](NumericalSemigroupPolynomial.md)
