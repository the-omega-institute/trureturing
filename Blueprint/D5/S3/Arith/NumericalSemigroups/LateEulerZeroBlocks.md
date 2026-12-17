# Late Euler zero blocks and the inverse-root power sums

## Abstract

Arbitrarily late degree-length blocks of zero Euler exponents constrain the inverse-root modes.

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

Let distinct complex modes with positive multiplicities give the divisor ghosts of an integer sequence. At a zero exponent, Möbius inversion restricts the ghost estimate to proper divisors. If the maximal modulus R exceeded one, the moments on every sufficiently late zero window normalized by R^N would tend to zero. Invert the fixed Vandermonde map on the distinct modes to contradict the positive norm of the maximal mode.

**Theorem 1.4 (exponent_eq_zero_of_bounded_moments).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_bounded_moments`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_bounded_moments` (`✓ std3`). ∎

*Citation.* Jakub Byszewski, Grzegorz Graff, and Thomas Ward (2021). *Dold sequences, periodic points, and dynamics*. DOI: [10.1112/blms.12531](https://doi.org/10.1112/blms.12531). URL: <https://arxiv.org/abs/2007.04031v4>.

*Commentary.*

For bounded divisor ghosts with |a_n|≤d, the Möbius sum for n e_n is at most 2d√n in norm. Integrality yields e_n=0 for n>4d². This is the bounded-to-finite-support argument of Byszewski–Graff–Ward, Lemma 2.8, credited to Babenko and Bogatyĭ, with an explicit divisor-pair bound.

**Theorem 1.5 (exponent_eq_zero_of_late_zero_blocks).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_late_zero_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_late_zero_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree (2021). *Cyclotomic exponent sequences of numerical semigroups*. DOI: [10.48550/arXiv.2101.08826](https://doi.org/10.48550/arXiv.2101.08826). URL: <https://arxiv.org/abs/2101.08826v1>.

*Commentary.*

Blocks of length the total multiplicity force the integer exponents to vanish for n greater than four times the square of that multiplicity.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.LateZeroBlocks`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_bounded_moments`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.exponent_eq_zero_of_late_zero_blocks`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.moments`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.norm_modes_le_one_of_late_zero_blocks`
- Dependency: [D5/S3/Analytic/GoldenTomography/FiniteVandermondeTomography](../../Analytic/GoldenTomography/FiniteVandermondeTomography.md)
