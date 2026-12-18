# Late Euler zero blocks and the inverse-root power sums

## Abstract

Arbitrarily late zero blocks of length r constrain r distinct inverse-root modes.

**Definition 1.1 (moments).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.moments`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.moments` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

The nth moment is the sum of the nth powers of the modes weighted by their natural multiplicities.

**Definition 1.2 (LateZeroBlocks).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.LateZeroBlocks`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.LateZeroBlocks` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

For every bound B there is a start N ≥ max(1,B) at which all entries with offsets j<d vanish.

**Theorem 1.3 (norm_modes_le_one_of_late_zero_blocks).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.norm_modes_le_one_of_late_zero_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.norm_modes_le_one_of_late_zero_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Let r distinct complex modes with positive multiplicities give the divisor ghosts of an integer sequence. Assume arbitrarily late blocks of r consecutive zeros. At each zero exponent, Möbius inversion restricts the ghost estimate to proper divisors. If the maximal modulus R exceeded one, the r moments at offsets j<r normalized by R^N would tend to zero along the late blocks. Invert the fixed Vandermonde map on those r readings to contradict the positive norm of the maximal mode. For r=0 there are no modes to bound.

**Theorem 1.4 (exponent_eq_zero_of_bounded_moments_of_divisor_count).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_bounded_moments_of_divisor_count`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_bounded_moments_of_divisor_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jakub Byszewski, Grzegorz Graff, and Thomas Ward (2021). *Dold sequences, periodic points, and dynamics*. DOI: [10.1112/blms.12531](https://doi.org/10.1112/blms.12531). URL: <https://arxiv.org/abs/2007.04031v4>.

*Commentary.*

For divisor ghosts bounded by d in norm, Möbius inversion gives n|e_n|≤d τ(n), where τ(n) counts positive divisors. Integrality gives e_n=0 at each positive index with d τ(n)<n. For prime n this condition is 2d<n.

**Theorem 1.5 (card_divisors_mul_lt_of_four_mul_sq_lt).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.card_divisors_mul_lt_of_four_mul_sq_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.card_divisors_mul_lt_of_four_mul_sq_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Pairing divisors with n divided by each divisor gives τ(n)≤2√n. If n>4d² then d τ(n)<n.

**Theorem 1.6 (exponent_eq_zero_of_bounded_moments).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_bounded_moments`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_bounded_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jakub Byszewski, Grzegorz Graff, and Thomas Ward (2021). *Dold sequences, periodic points, and dynamics*. DOI: [10.1112/blms.12531](https://doi.org/10.1112/blms.12531). URL: <https://arxiv.org/abs/2007.04031v4>.

*Commentary.*

Combining the divisor-count test with the divisor-pair bound gives e_n=0 for n>4d². Byszewski–Graff–Ward, Lemma 2.8, credits the bounded-to-finite-support implication to Babenko and Bogatyĭ.

**Theorem 1.7 (exponent_eq_zero_of_late_zero_blocks_of_divisor_count).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_late_zero_blocks_of_divisor_count`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_late_zero_blocks_of_divisor_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Late blocks of distinct-mode length bound the mode norms by one. The positive-index moments are then bounded by the total multiplicity d, so d τ(n)<n gives e_n=0.

**Theorem 1.8 (exponent_eq_zero_of_late_zero_blocks).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_late_zero_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_late_zero_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Let r be the number of distinct modes and d the sum of their positive multiplicities. Late zero blocks of length r give the mode bound, hence all positive-index moments have norm at most d. The bounded-moments estimate gives e_n=0 for n>4d².

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.LateZeroBlocks`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.card_divisors_mul_lt_of_four_mul_sq_lt`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_bounded_moments`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_bounded_moments_of_divisor_count`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_late_zero_blocks`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_late_zero_blocks_of_divisor_count`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.moments`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.norm_modes_le_one_of_late_zero_blocks`
- Dependency: [D5/S3/Analytic/GoldenTomography/FiniteVandermondeTomography](../../Analytic/GoldenTomography/FiniteVandermondeTomography.md)
