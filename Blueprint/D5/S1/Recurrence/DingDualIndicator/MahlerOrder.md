# The Mahler order of Ding’s modulus-two dual indicator series

## Abstract

The modulus-two dual indicator series has least homogeneous 2-Mahler order five.

**Definition 1.1 (The ordinary generating series).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.modulusTwoSeries`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.modulusTwoSeries` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

The coefficient of x to the power n in F is b(1,n), the nth term of Ding’s dual indicator recurrence at modulus 2, cast into the rationals. The residue-block digit transitions describe all its coefficients.

**Definition 1.2 (Homogeneous order with polynomial coefficients).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.HasHomogeneousMahlerOrder`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.HasHomogeneousMahlerOrder` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

A relation of order k is a zero sum of the terms pᵢ(x) F(x^(2^i)) for i from 0 through k, with pₖ nonzero. The pᵢ are rational polynomials. Multiplying by a common denominator preserves the last nonzero coefficient and gives the equivalent order problem over the rational function field.

**Definition 1.3 (The operator from maximal minors).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.modulusTwoOperator`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.modulusTwoOperator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

At a common substitution level, six rows express the six dilations of F in terms of the five reduced coordinates. Deleting row i and taking its five-by-five determinant with sign (−1)^i gives pᵢ. The last coefficient evaluates to −36 at x = 1.

**Definition 1.4 (The set of homogeneous orders).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.homogeneousMahlerOrders`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.homogeneousMahlerOrders` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

The set contains each natural number for which a homogeneous relation of that order exists for the given series.

**Theorem 1.5 (The least order is five).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.ding_q5_modulus_two`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.ding_q5_modulus_two` (`✓ std3`). ∎

*Resolves.* `Problems/ding-2026-dual-indicator-mahler-order-modulus-two` (proved) by `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.ding_q5_modulus_two`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ding-2026-dual-indicator-mahler-order-modulus-two","declaration_gid":"D5/S1/Recurrence/DingDualIndicator/MahlerOrder.ding_q5_modulus_two","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

The set of homogeneous orders contains five. Every member of that set is at least five. This settles the modulus-two case of Section 13, Question 5 in arXiv:2612.17056v2.

Two constraints propagate under x ↦ x² and their constant terms vanish. They reduce the seven digit coordinates to a vector U satisfying U(x) = N(x) U(x²). The entries of N have degree at most three and its determinant is 2x⁴(1 + x + x²).

A nonzero polynomial row annihilating U stays nonzero after multiplication by N. Its even and odd coefficient sections each annihilate U and lower every degree bound above three. The twenty coefficient tests through degree three have determinant −98304, which excludes the remaining relations.

The same coefficient splitting modulo sixteen transfers independence to U(x^16). The first five observation rows have determinant 6 at x = 1, so the first five dilations of F are independent. The six rows used for the cofactor operator give the relation of order five.

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.HasHomogeneousMahlerOrder`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.ding_q5_modulus_two`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.homogeneousMahlerOrders`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.modulusTwoOperator`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.modulusTwoSeries`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/KernelRank](KernelRank.md)
