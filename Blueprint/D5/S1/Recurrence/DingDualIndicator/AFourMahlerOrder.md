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

The digit series satisfy V₉ = xV₆ with zero-based indices. Deleting coordinate nine gives an eleven-coordinate system. Its transition matrix B has degree at most three and determinant one at zero.

The forty-four coefficient tests have determinant 84 modulo 101. Multiplication by B followed by even and odd sections sends a relation of degree at most D to relations of degree at most floor((D + 3)/2). The base test and invertibility give independence at every degree.

Sections modulo 1024 preserve independence at the common dilation. The level-ten observation determinant is 83 at x = 2 modulo 101. This excludes all orders through ten. The top cofactor is the negative product of that determinant and the determinant of B at the last substitution. Its modular evaluation is 5. The theorem also certifies the named operator’s whole-series identity and nonzero top coefficient.

The result addresses the modulus-four minimal-equation clause of Question 5. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.aFourOperator`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.aFourSeries`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.ding_q5_a_four`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/AFourDigitModel](AFourDigitModel.md)
