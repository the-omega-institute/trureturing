# The order lower bound for Ding’s modulus-six indicator series

## Abstract

The common-dilation matrix gives a lower bound of twenty-one for Ding's modulus-six series.

**Theorem 1.1 (Order at least twenty-one).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.order_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.order_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

At the common dilation 2²⁰, the three adjacent selector rows and the 21 observation rows have determinant 58 at x = 2 modulo 101.

For every nonnegative k, a homogeneous equation with nonzero last coefficient over ℚ[x] or ℚ(x) has k ≥ 21.

**Lemma 1.2 (Observation projection of a relation on the stack).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.order_of_annihilating_row`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.order_of_annihilating_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

A relation on the level-21 matrix yields a homogeneous equation on the scalar series, because its first three terms vanish on the coordinate series. The final minor has residue 28 modulo 101 at x = 2, so a relation with that minor as its last coefficient attains order 21.

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.order_lower_bound`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.order_of_annihilating_row`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/ASixRelations](ASixRelations.md)
