# The Mahler order of Ding’s modulus-eight indicator series

## Abstract

Ding’s original modulus-eight series has least homogeneous 2-Mahler order twenty-one.

**Definition 1.1 (Original modulus-eight series).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.aEightSeries`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.aEightSeries` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The coefficients follow Equation (10.1) at modulus eight with initial values a₈(0) = 0 and a₈(1) = 1. https://arxiv.org/html/2612.17056v2#S10.E1

**Definition 1.2 (Signed-minor operator).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.aEightOperator`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.aEightOperator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

At common dilation 2ˢ, row i of the observation matrix starts with the output row at x^(2^i) and multiplies on the right by the transitions at x^(2^j) for j = i, …, s − 1 in increasing order. At s = 21, delete row i and multiply its maximal minor by (−1)^i to obtain the coefficient cᵢ(x), for i = 0, …, 21.

**Theorem 1.3 (Least homogeneous order twenty-one).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.ding_q5_a_eight`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.ding_q5_a_eight` (`✓ std3`). ∎

*Resolves.* `Problems/ding-2026-original-indicator-mahler-order-modulus-eight` (proved) by `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.ding_q5_a_eight`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ding-2026-original-indicator-mahler-order-modulus-eight","declaration_gid":"D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.ding_q5_a_eight","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

Let A₈ be the ordinary generating series of the original modulus-eight sequence. For every k ≥ 0 and p₀, …, pₖ in ℚ[x] with pₖ ≠ 0, the following identity in ℚ[[x]] forces k ≥ 21.

$\sum_{i=0}^{k}\,p_{i}(x)\,A_8(x^{2^{i}}) = 0$

The operator aEightOperator has c₂₁ ≠ 0 and satisfies

$\sum_{i=0}^{21}\,c_{i}(x)\,A_8(x^{2^{i}}) = 0$

in ℚ[[x]]. These coefficients also give order twenty-one in ℚ((x)). Multiplication by a common nonzero denominator preserves the order of any equation over ℚ(x).

Three of the 24 digit series are x times retained series. The resulting 21 coordinates have a transition N(x) of degree at most three. An 84-column coefficient test excludes relations of degree at most three. For greater degree D, multiplication by N(x) and taking even and odd sections reduces the degree to ⌊(D + 3)/2⌋. The nonzero determinant of N(x) then gives polynomial independence of the coordinates.

Sections modulo 2²⁰ transfer this independence to the common dilation. The invertible level-twenty observation over ℚ(x) then gives independence of the first twenty-one scalar dilations. At level twenty-one the signed minors annihilate the rows by the adjugate identity for the observation matrix padded with a zero first column. The last minor is the product of the level-twenty observation determinant and the final transition determinant, with sign (−1)²¹.

This settles the homogeneous scalar minimal-equation subcase for the original a₈ in Question 5. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1

## References

- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.aEightOperator`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.aEightSeries`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.ding_q5_a_eight`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/AFiveMahlerOrder](../DingDualIndicator/AFiveMahlerOrder.md)
- Dependency: [D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData](AEightMahlerCertificateData.md)
- Dependency: [D5/S1/Recurrence/DingOriginalIndicator/Transcendence](Transcendence.md)
