# The Mahler order of Ding’s modulus-four indicator series

## Abstract

Ding’s original modulus-four indicator series has least homogeneous 2-Mahler order eleven.

**Definition 1.1 (Ordinary generating series).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.aFourSeries`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.aFourSeries` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

Each coefficient is the rational cast of the corresponding term of Ding’s original modulus-four indicator recurrence.

**Definition 1.2 (Signed-minor operator).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.aFourOperator`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.aFourOperator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The coefficient at index i is the determinant of the level-eleven observation matrix with row i deleted, multiplied by (−1)^i. Cofactor expansion gives the polynomial row relation.

**Theorem 1.3 (Least homogeneous order eleven).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.ding_q5_a_four`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.ding_q5_a_four` (`✓ std3`). ∎

*Resolves.* `Problems/ding-2026-original-indicator-mahler-order-modulus-four` (proved) by `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.ding_q5_a_four`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ding-2026-original-indicator-mahler-order-modulus-four","declaration_gid":"D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.ding_q5_a_four","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

Let A₄(x) = ∑ₙ≥₀ a₄(n)xⁿ ∈ ℚ[[x]] be the ordinary generating series of Ding’s original modulus-four indicator sequence, with coefficients cast to ℚ.

For every k ∈ ℕ and all polynomials p₀, …, pₖ ∈ ℚ[x] with pₖ ≠ 0, the following identity in ℚ[[x]] implies k ≥ 11.

$\sum_{i=0}^{k}\,p_{i}(x)\,A_4(x^{2^{i}}) = 0$

Order 11 is attained by aFourOperator. Its coefficients cᵢ = aFourOperator(i) ∈ ℚ[x] for i = 0, …, 11 satisfy c₁₁ ≠ 0 and the following identity in ℚ[[x]].

$\sum_{i=0}^{11}\,c_{i}(x)\,A_4(x^{2^{i}}) = 0$

The digit series satisfy V₉ = xV₆ with zero-based indices. Deleting coordinate nine gives an eleven-coordinate system with transition matrix B whose entries are integer polynomials of degree at most three. Its determinant evaluates to 1 at x = 0 and 62 at x = 5 modulo 101. Thus det B is a nonzero nonunit in ℚ[x], and B is invertible over ℚ(x).

The 44 × 44 coefficient matrix for degrees through three has determinant 84 modulo 101. For D > 3, right multiplication by B followed by even and odd sections sends a relation of degree at most D to two relations of degree at most floor((D + 3)/2). The two sections determine the product row, and the adjugate identity with det B ≠ 0 makes right multiplication by B injective on ℚ[x]¹¹. The degree-three test therefore gives polynomial independence in every degree.

Sections modulo 1024 preserve independence at the common dilation. The level-ten observation determinant is 83 at x = 2 modulo 101. This excludes all orders through ten. The top cofactor is the negative product of that determinant and the determinant of B at the last substitution. It evaluates to 5 at x = 2 modulo 101.

The result addresses the modulus-four minimal-equation clause of Question 5. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.aFourOperator`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.aFourSeries`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.ding_q5_a_four`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/AFourDigitModel](AFourDigitModel.md)
