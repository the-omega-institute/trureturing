# The Mahler order of Ding’s modulus-six indicator series

## Abstract

Ding’s original modulus-six indicator series has least homogeneous 2-Mahler order twenty-one.

**Definition 1.1 (Order over rational functions).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.HasRationalMahlerOrder`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.HasRationalMahlerOrder` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For every series A in ℚ[[x]] and every k ≥ 0, order k means that some tuple of rational functions p₀, …, pₖ with pₖ ≠ 0 gives ∑ᵢ pᵢ(x)A(x^(2ⁱ)) = 0 in ℚ((x)). Rational functions act by expansion at zero.

**Definition 1.2 (Attaining cofactor equation).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.aSixOperator`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.aSixOperator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

In the common level-21 matrix, the three selector rows precede the 22 observation rows. Coefficient i is the minor formed by deleting row 3 + i, with sign (−1) to the power 3 + i.

**Theorem 1.3 (Least homogeneous order twenty-one).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.ding_q5_a_six`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.ding_q5_a_six` (`✓ std3`). ∎

*Resolves.* `Problems/ding-2026-original-indicator-mahler-order-modulus-six` (proved) by `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.ding_q5_a_six`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ding-2026-original-indicator-mahler-order-modulus-six","declaration_gid":"D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.ding_q5_a_six","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

Let A₆(x) = ∑ₙ≥₀ a₆(n)xⁿ be the ordinary generating series of the original recurrence. For any k ≥ 0 and polynomials p₀, …, pₖ in ℚ[x] with pₖ ≠ 0, the identity ∑ᵢ pᵢ(x)A₆(x^(2ⁱ)) = 0 in ℚ[[x]] implies k ≥ 21.

At the common dilation 2²⁰, the three selector rows and 21 scalar observation rows form a square matrix of determinant 58 at x = 2 modulo 101. The polynomial relation theorem for the dilated coordinates makes this determinant a certificate of scalar independence through order 20.

The signed maximal minors at common level 21 annihilate the stacked matrix. The selector rows vanish on the digit series, so the observation cofactors give the claimed homogeneous equation. Its last coefficient has residue 28 at x = 2 modulo 101.

For any k ≥ 0 and any tuple p₀, …, pₖ in ℚ(x) with pₖ ≠ 0, the corresponding zero identity in ℚ((x)) at zero implies k ≥ 21. Clearing a common nonzero denominator preserves the order, and the inclusion of power series into Laurent series preserves the equation.

This resolves the original modulus-six minimal-equation clause of Question 5. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.HasRationalMahlerOrder`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.aSixOperator`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.ding_q5_a_six`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder](AFourMahlerOrder.md)
- Dependency: [D5/S1/Recurrence/DingDualIndicator/ASixRelations](ASixRelations.md)
