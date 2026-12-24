# The Mahler order of Ding’s modulus-seven indicator series

## Abstract

Ding’s original modulus-seven series has least homogeneous 2-Mahler order sixteen.

**Definition 1.1 (Observation at a common dilation).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.observation`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.observation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

At level s the row indexed by i ranges over 0 ≤ i ≤ s. It is the output row c multiplied on the right by M(x^(2^j)) for j = i, …, s − 1 in increasing order. The empty product gives c.

**Definition 1.2 (Signed-minor operator).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.aSevenOperator`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.aSevenOperator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For each i = 0, …, 16 delete row i of the level-sixteen observation matrix and multiply the resulting determinant by (−1)^i. These are the coefficients cᵢ(x) of the exact operator, acting on the left of the iterates of T with Tf(x) = f(x²).

**Theorem 1.3 (Least homogeneous order sixteen).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.ding_q5_a_seven`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.ding_q5_a_seven` (`✓ std3`). ∎

*Resolves.* `Problems/ding-2026-original-indicator-mahler-order-modulus-seven` (proved) by `D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.ding_q5_a_seven`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ding-2026-original-indicator-mahler-order-modulus-seven","declaration_gid":"D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.ding_q5_a_seven","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

Let A₇ be the ordinary generating series of the original modulus-seven sequence in Equation (10.1). For every k ≥ 0, take p₀, …, pₖ in ℚ(x) with pₖ ≠ 0. If the following identity holds in ℚ((x)), then k ≥ 16.

$\sum_{i=0}^{k}\,p_{i}(x)\,A_7(x^{2^{i}}) = 0$

The same lower bound holds for coefficients in ℚ[x] and the identity in ℚ[[x]]. The polynomial coefficients from aSevenOperator have c₁₆ ≠ 0 and satisfy the identity

$\sum_{i=0}^{16}\,c_{i}(x)\,A_7(x^{2^{i}}) = 0$

in ℚ[[x]]. They also give order sixteen in ℚ((x)). A common nonzero denominator takes a rational-function equation back to a polynomial equation of the same order.

At the common dilation 2¹⁵, polynomial independence of the sixteen digit series follows by taking sections modulo 2¹⁵. The level-fifteen observation determinant evaluates to 23 at x = 2 modulo 101. The adjugate then gives independence of the first sixteen scalar dilations.

Adjoin a zero first column to the level-sixteen observation matrix to form a square matrix pad with determinant zero. The first row of adj(pad) consists of the signed minors. The identity adj(pad) · pad = det(pad) I = 0 shows that this row annihilates the remaining columns, giving the operator identity. Its top coefficient is the product of the level-fifteen observation determinant and the determinant of M(x^(2^15)). The factors at x = 2 modulo 101 are 23 and 81, giving 45.

This settles the modulus-seven minimal-equation clause of Question 5. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1

## References

- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.aSevenOperator`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.ding_q5_a_seven`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder.observation`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/AFiveMahlerOrder](../DingDualIndicator/AFiveMahlerOrder.md)
- Dependency: [D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates](ASevenCoordinates.md)
