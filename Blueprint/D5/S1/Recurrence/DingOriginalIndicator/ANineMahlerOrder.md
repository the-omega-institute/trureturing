# The Mahler order of Ding’s modulus-nine indicator series

## Abstract

Ding’s original modulus-nine series has least homogeneous 2-Mahler order twenty-two.

**Definition 1.1 (Original modulus-nine series).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.aNineSeries`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.aNineSeries` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The coefficients follow Equation (10.1) at modulus nine with initial values a₉(0) = 0 and a₉(1) = 1. https://arxiv.org/html/2612.17056v2#S10.E1

**Definition 1.2 (Signed-minor operator).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.aNineOperator`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.aNineOperator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

At common dilation 2ˢ, row i of the observation matrix starts with the output row at x^(2^i) and multiplies on the right by the transitions at x^(2^j) for j = i, …, s − 1 in increasing order. At s = 22, delete row i and multiply its maximal minor by (−1)^i to obtain the coefficient cᵢ(x), for i = 0, …, 22.

**Theorem 1.3 (Least homogeneous order twenty-two).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.ding_q5_a_nine`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.ding_q5_a_nine` (`✓ std3`). ∎

*Resolves.* `Problems/ding-2026-original-indicator-mahler-order-modulus-nine` (proved) by `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.ding_q5_a_nine`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ding-2026-original-indicator-mahler-order-modulus-nine","declaration_gid":"D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.ding_q5_a_nine","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

Let A₉ be the ordinary generating series of the original modulus-nine sequence. For every k ≥ 0 and p₀, …, pₖ in ℚ[x] with pₖ ≠ 0, the following identity in ℚ[[x]] forces k ≥ 22.

$\sum_{i=0}^{k}\,p_{i}(x)\,A_9(x^{2^{i}}) = 0$

The operator aNineOperator has c₂₂ ≠ 0 and satisfies

$\sum_{i=0}^{22}\,c_{i}(x)\,A_9(x^{2^{i}}) = 0$

in ℚ[[x]]. These coefficients also give order twenty-two in ℚ((x)). Multiplication by a common nonzero denominator preserves the order of any equation over ℚ(x).

The normalized residue pairs include (1,j) for 0 ≤ j ≤ 8 and the classes (3,1) and (6,1). In the raw ordering with the seed at index zero, the two exceptional first-value coordinates satisfy R₁₉ = x R₁₄ and R₂₁ = x R₈. Deleting these coordinates gives a system V(x) = N(x)V(x²) of dimension 22.

The polynomial degree allowance is two at reduced indices 8 and 14 and one elsewhere. The 46-column coefficient minor excludes relations within this allowance. For a relation whose degrees exceed the allowance by at most D > 0, multiplication by N(x) followed by either binary section reduces the excess to at most ⌊D/2⌋. The determinant of N(x) is a nonzero polynomial, so right multiplication by N(x) is injective on polynomial rows. The two sections reconstruct the multiplied row, which gives polynomial independence of the coordinates. Since det N(1) = 0, N(x) has no inverse over ℚ[x].

Sections modulo 2²¹ transfer this independence to the common dilation. At level twenty-one the observation determinant is nonzero, giving independence of the first twenty-two scalar dilations. At level twenty-two the signed minors annihilate the columns. The last coefficient is the product of the level-twenty-one observation determinant and the final transition determinant. At x = 2 their product is 15 · 51 = 58 modulo 101.

This settles the homogeneous scalar minimal-equation subcase for the original a₉ in Question 5. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1

## References

- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.aNineOperator`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.aNineSeries`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.ding_q5_a_nine`
- Dependency: [D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder](AEightMahlerOrder.md)
- Dependency: [D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData](ANineMahlerCertificateData.md)
