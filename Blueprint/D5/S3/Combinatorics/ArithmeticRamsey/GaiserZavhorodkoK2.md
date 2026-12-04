# The two-summand case of Gaiser–Zavhorodko Open Problem 5.1

## Abstract

Every red and blue colouring of the integers from 1 through 3l contains one of the prescribed solutions when l is at least 98.

**Theorem 1.1 (A red Schur triple or a blue unit-fraction solution).**

Lean statement: `D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoK2.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoK2.result` (`✓ std3`). ∎

*Resolves.* `Problems/gaiser-zavhorodko-2026-problem-5-1-k2` (proved) by `D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoK2.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"gaiser-zavhorodko-2026-problem-5-1-k2","declaration_gid":"D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoK2.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Collier Gaiser and Mykyta Zavhorodko (2026). *Off-diagonal Rado numbers for equations with unit fractions*. DOI: [10.48550/arXiv.2612.02949](https://doi.org/10.48550/arXiv.2612.02949). URL: <https://arxiv.org/abs/2612.02949v1>.

*Commentary.*

For every natural l at least 98 and every two-colouring of the closed interval [1,3l], there are red entries a, b, and a+b in the interval, or there is a blue entry v and a list of exactly l blue entries in the interval whose rational reciprocals sum to 1/v. Entries may repeat. The Lean colouring function is defined on the naturals, but the conclusion reads it only on [1,3l]. Every interval colouring extends to such a function.

If 1 is blue, symmetric denominators about l give the two half-sums when the parity matches a small red entry. For odd l with 3 blue, two short groups of reciprocals instead force a red Schur triple.

If 1 is red, avoiding red sums and blue reciprocals forces all positive multiples of 12 through l-2 to be blue. A blue multiple y of 16 close to 3l and coprime to 3 then gives a block of 5y/16 copies of 1/y. The denominators 48 and 96 supply a block of length 4, 5, or 6 with sum 1/16. Choosing the length modulo 3 leaves room for a block of x/8 copies of 1/x, where x is a positive multiple of 24 at most l-2. Together the three blocks sum to 1/2.

Taking the least forcing endpoint gives f(L_2,U_l) at most 3l for every l at least 98. The least sufficient cutoff and the branches k at least 3 remain open here.

## References

- Truth anchor: `D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoK2.result`
