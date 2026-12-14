# Telveenus's linear complete permutation polynomial count

## Abstract

The full affine counts at moduli 5 and 25 refute Telveenus's Conjecture 19.

**Definition 1.1 (Conjecture 19).**

Lean statement: `D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.claim`

*Formalization.* `D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.claim` (`✓ std3`).

*Citation.* A. Telveenus (2026). *Permutation Polynomials over ℤₙ and T-quaternion Rings*. DOI: [10.48550/arXiv.2608.09136](https://doi.org/10.48550/arXiv.2608.09136). URL: <https://arxiv.org/abs/2608.09136v2>.

*Commentary.*

For each prime p > 3, the conjecture asserts that a constant c depending only on p gives the full count c p^(2e − 2) at every natural exponent e, including zero.

The counted objects are formal polynomials AX + B of degree one over (Z/p^e Z)[t]/(t² + 3), where t corresponds to i + j + k in the paper. Evaluation of both AX + B and (A + 1)X + B must be bijective.

**Theorem 1.2 (A counterexample at p = 5).**

Lean statement: `D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/telveenus-2026-linear-complete-permutation-count` (refuted) by `D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"telveenus-2026-linear-complete-permutation-count","declaration_gid":"D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* A. Telveenus (2026). *Permutation Polynomials over ℤₙ and T-quaternion Rings*. DOI: [10.48550/arXiv.2608.09136](https://doi.org/10.48550/arXiv.2608.09136). URL: <https://arxiv.org/abs/2608.09136v2>.

*Commentary.*

An affine evaluation is bijective exactly when its slope is a unit. For A = w + at, test the norms w² + 3a² and (w + 1)² + 3a² for invertibility modulo p^e. At moduli 5 and 25 the tests select 23 and 575 slopes, respectively.

Every admissible slope admits all p^(2e) constants. Evaluation at 0 gives B, and evaluation at 1 then determines A. The full counts are 575 and 359,375. The claimed multiplier of 25 would instead give 14,375 at exponent two.

Programme-2 counts slopes. Equivalently, this is the count with B fixed to zero, one affine map per class modulo addition of an output constant. Its multiplier at p = 5 is 25, while the full count has multiplier 625.

## References

- Truth anchor: `D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.claim`
- Truth anchor: `D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.result`
