# Exact cubic counts over Telveenus's T-quaternion ring

## Abstract

The residue field sizes and the reduction kernel size give both exact cubic counts for every n > 2.

Section 4 of Telveenus's paper (arXiv:2608.09136v2, p. 8) asks for a formula or a relation between cubic permutation and complete permutation polynomials over the T-quaternion ring for n > 2. Write its elements as w + at with t = i + j + k. The quaternion cross terms cancel in pairs, so t² = −3. The resulting ring is (ℤ/nℤ)[t]/(t² + 3).

Take the multiset of residue field sizes q of this ring. Each distinct prime p dividing n contributes one p for p = 2 or 3, two copies of p for p ≡ 1 mod 3, and one p² for p ≡ 2 mod 3 with p > 3. Let K be n² divided by the product of these sizes. This is the size of the kernel of reduction to the product of the residue fields.

**Theorem 1.1 (Exact cubic permutation polynomial count).**

Lean statement: `D5/S3/Algebra/FiniteRings/Telveenus/Counts.cubic_permutation_card`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/Telveenus/Counts.cubic_permutation_card` (`✓ std3`). ∎

*Resolves.* `Problems/telveenus-2026-cubic-permutation-count` (proved) by `D5/S3/Algebra/FiniteRings/Telveenus/Counts.cubic_permutation_card` and `D5/S3/Algebra/FiniteRings/Telveenus/Counts.cubic_complete_card`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"telveenus-2026-cubic-permutation-count","declaration_gid":"D5/S3/Algebra/FiniteRings/Telveenus/Counts.cubic_permutation_card","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"telveenus-2026-cubic-permutation-count","declaration_gid":"D5/S3/Algebra/FiniteRings/Telveenus/Counts.cubic_complete_card","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* A. Telveenus (2026). *Permutation Polynomials over ℤₙ and T-quaternion Rings*. DOI: [10.48550/arXiv.2608.09136](https://doi.org/10.48550/arXiv.2608.09136). URL: <https://arxiv.org/abs/2608.09136v2>.

*Commentary.*

For n > 2, count the formal polynomials of degree three whose evaluation is bijective. All constants are included. The count is K³(ηK − 1) times the product of q(q − 1) over the residue fields, where η = 2 if 3 divides n and η = 1 otherwise. The prime 3 contributes the extra factor in the unrestricted product. Subtract the product of prime-power counts with cubic coefficient zero to obtain the exact-degree count.

**Theorem 1.2 (Exact cubic complete permutation polynomial count).**

Lean statement: `D5/S3/Algebra/FiniteRings/Telveenus/Counts.cubic_complete_card`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/Telveenus/Counts.cubic_complete_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. Telveenus (2026). *Permutation Polynomials over ℤₙ and T-quaternion Rings*. DOI: [10.48550/arXiv.2608.09136](https://doi.org/10.48550/arXiv.2608.09136). URL: <https://arxiv.org/abs/2608.09136v2>.

*Commentary.*

For n > 2, count the formal polynomials of degree three for which both f and f + X evaluate bijectively. All constants are included. The count is K³(K − 1) times the product of q(q − 2) over the residue fields. There is no extra factor at 3 for completeness. The factor at q = 2 gives zero for every even modulus.

## References

- Truth anchor: `D5/S3/Algebra/FiniteRings/Telveenus/Counts.cubic_complete_card`
- Truth anchor: `D5/S3/Algebra/FiniteRings/Telveenus/Counts.cubic_permutation_card`
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/PolynomialCounts](PolynomialCounts.md)
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/RamifiedThree](RamifiedThree.md)
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/RamifiedTwo](RamifiedTwo.md)
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/Unramified](Unramified.md)
