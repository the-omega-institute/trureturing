# Late zero blocks imply cyclotomicity

## Abstract

Arbitrarily late zero blocks of distinct inverse-root length imply cyclotomic factorization for numerical semigroups.

**Definition 1.1 (eulerExponent).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.eulerExponent`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.eulerExponent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

The exponent of 1-X^n for n>0 is the opposite of ledger entry n-1.

**Definition 1.2 (distinctInverseRootCount).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.distinctInverseRootCount`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.distinctInverseRootCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Count the distinct roots of the reverse polynomial after mapping its coefficients to ℂ. For constant coefficient one, these are the inverse roots.

**Theorem 1.3 (distinctInverseRootCount_le_natDegree).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.distinctInverseRootCount_le_natDegree`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.distinctInverseRootCount_le_natDegree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

The multiset of roots bounds the distinct root count. Its size is bounded by the degree of the reverse, which is at most the original degree.

**Theorem 1.4 (polynomial_exponent_eq_zero_of_distinct_inverse_root_blocks).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.polynomial_exponent_eq_zero_of_distinct_inverse_root_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.polynomial_exponent_eq_zero_of_distinct_inverse_root_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

The represented constant coefficient is one. The inverse-root power sums are the divisor ghosts by Möbius inversion of Ciolan et al., Lemma 3.5, equation (16), p. 10. The Vandermonde argument uses late blocks of length r, the distinct inverse-root count. If d is the polynomial degree and τ(n) counts the positive divisors of n, then d τ(n)<n forces e_n=0.

**Theorem 1.5 (polynomial_exponent_eq_zero_of_late_zero_blocks).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.polynomial_exponent_eq_zero_of_late_zero_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.polynomial_exponent_eq_zero_of_late_zero_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Truncate each degree-length window to its first r entries and apply the distinct inverse-root theorem with the uniform divisor bound. Here r≤d and the cutoff is e_n=0 for n>4d².

**Theorem 1.6 (lateZeroBlocks_natDegree_iff_finite_euler_ledger).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.lateZeroBlocks_natDegree_iff_finite_euler_ledger`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.lateZeroBlocks_natDegree_iff_finite_euler_ledger` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

For a polynomial with a represented ledger, the degree-length condition gives a zero tail by the uniform cutoff. A zero tail gives late blocks of every fixed length by taking the start beyond that tail boundary.

**Theorem 1.7 (cyclotomic_of_distinct_inverse_root_blocks).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_distinct_inverse_root_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_distinct_inverse_root_blocks` (`✓ std3`). ∎

*Resolves.* `Problems/ciolan-2021-cyclotomic-exponent-zero-blocks` (proved) by `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_distinct_inverse_root_blocks`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ciolan-2021-cyclotomic-exponent-zero-blocks","declaration_gid":"D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_distinct_inverse_root_blocks","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

For an additive submonoid and any cutoff, late blocks of distinct inverse-root length force the represented finite-gap polynomial to be an actual cyclotomic product. The degree-squared bound makes the ledger finite. Evaluation at one is one, so the finite-ledger factorization applies. The degree-zero polynomial gives an empty product.

**Theorem 1.8 (cyclotomic_of_late_zero_blocks).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_late_zero_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_late_zero_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

The degree-length result is a direct specialization of the distinct inverse-root criterion. For a conductor cutoff, coe_semigroupPolynomial identifies the finite-gap polynomial with (1−X) times the Hilbert series, giving the original sufficient condition for numerical semigroups. The degree-zero polynomial one gives the empty product. For numerical semigroups, Ciolan et al., Proposition 2.4 supplies the implication from a cyclotomic product to finite exponent support. Priority for the precise late-window criterion remains open.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_distinct_inverse_root_blocks`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_late_zero_blocks`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.distinctInverseRootCount`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.distinctInverseRootCount_le_natDegree`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.eulerExponent`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.lateZeroBlocks_natDegree_iff_finite_euler_ledger`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.polynomial_exponent_eq_zero_of_distinct_inverse_root_blocks`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.polynomial_exponent_eq_zero_of_late_zero_blocks`
- Dependency: [D5/S1/Recurrence/Witt/HannaDiagonalGhostPowerIntegrality](../../../S1/Recurrence/Witt/HannaDiagonalGhostPowerIntegrality.md)
- Dependency: [D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic](FiniteEulerCyclotomic.md)
- Dependency: [D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks](LateEulerZeroBlocks.md)
- Narrative reference: [D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial](NumericalSemigroupPolynomial.md)
