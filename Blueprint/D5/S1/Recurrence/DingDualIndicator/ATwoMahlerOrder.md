# The Mahler order of Ding’s original modulus-two indicator series

## Abstract

Ding’s original modulus-two indicator series has least homogeneous 2-Mahler order six.

**Definition 1.1 (The original indicator recurrence).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.aTwo`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.aTwo` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The initial values are a₂(0) = 0 and a₂(1) = 1. The even term a₂(2n) equals a₂(n). For n ≥ 1 the odd term is a₂(n) + a₂(n + (a₂(n) mod 2)). The parity indicator is one exactly when two does not divide a₂(n). This is (10.1) of arXiv:2612.17056v2. https://arxiv.org/html/2612.17056v2#S10.E1

**Definition 1.2 (The ordinary generating series).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.aTwoSeries`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.aTwoSeries` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The coefficient of xⁿ in A is the natural number a₂(n) cast into the rationals.

**Definition 1.3 (The signed-minor operator).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.aTwoOperator`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.aTwoOperator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

At level s the observation row i is the output row multiplied successively by T(x^(2^i)) through T(x^(2^(s−1))). The last row is the output row. At level six, deleting row i and taking the resulting determinant with sign (−1)^i gives pᵢ. These cofactors annihilate the observation matrix and give the whole-series relation among A(x^(2^i)) for 0 ≤ i ≤ 6.

The last minor factors as the level-five observation determinant times det T(x^32). Their evaluations at 1 are 2 and 3, so p₆(1) = 6.

**Theorem 1.4 (The least order is six).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.ding_q5_a_two`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.ding_q5_a_two` (`✓ std3`). ∎

*Resolves.* `Problems/ding-2026-original-indicator-mahler-order-modulus-two` (proved) by `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.ding_q5_a_two`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ding-2026-original-indicator-mahler-order-modulus-two","declaration_gid":"D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.ding_q5_a_two","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The set of homogeneous 2-Mahler orders contains six and every member is at least six. The order uses polynomial coefficients over the rationals and requires the coefficient of the last dilation to be nonzero. This settles the a₂ minimal-equation clause of Section 13, Question 5. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1

The six digit coordinates record the initial state, the even first entry, the odd–even pair and the odd–odd pair. The digit laws give W(x) = T(x) W(x²), with T of degree one and determinant 1 + 2x. The sum of the three first-entry coordinates gives A.

Multiplication by T and splitting into even and odd coefficient sections lowers an annihilator row’s degree bound D to floor((D + 1)/2). The degree-one test has determinant 512. Coefficient sections modulo 32 transfer independence to W(x^32). The level-five observation determinant is 2 at x = 1, giving independence of the first six dilations and excluding every smaller order.

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.aTwo`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.aTwoOperator`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.aTwoSeries`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.ding_q5_a_two`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/MahlerOrder](MahlerOrder.md)
