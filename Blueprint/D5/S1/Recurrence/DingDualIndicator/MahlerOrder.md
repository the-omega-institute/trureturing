# The Mahler order of Ding’s modulus-two dual indicator series

## Abstract

The modulus-two dual indicator series has least homogeneous 2-Mahler order five.

**Definition 1.1 (The ordinary generating series).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.modulusTwoSeries`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.modulusTwoSeries` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

The coefficient of x to the power n in F is b₂(n), the nth term of Ding’s dual indicator recurrence at modulus 2, cast into the rationals. In Lean this sequence is b 1, indexed by the exponent in 2¹.

**Definition 1.2 (Homogeneous order with polynomial coefficients).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.HasHomogeneousMahlerOrder`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.HasHomogeneousMahlerOrder` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

A relation of order k is a zero sum of the terms pᵢ(x) F(x^(2^i)) for i from 0 through k in the rational formal power series ring. The pᵢ are rational polynomials and only pₖ is required to be nonzero. Embed rational functions in the formal Laurent series field at x = 0. Multiplication by a common nonzero polynomial denominator preserves the order and gives a polynomial relation. Every polynomial relation also holds in the Laurent series field.

**Definition 1.3 (The operator from maximal minors).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.modulusTwoOperator`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.modulusTwoOperator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

At a common substitution level, six rows express the six dilations of F in terms of the five coordinates at x^32. Deleting row i and taking its five-by-five determinant with sign (−1)^i gives pᵢ. The last coefficient evaluates to −36 at x = 1.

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

The set of homogeneous orders contains five. Every member of that set is at least five. This settles the minimal-equation clause for b₂ in Section 13, Question 5 of Ding’s arXiv:2612.17056v2. The other minimal equations and the transcendence and algebraic independence clauses are open in this formalization. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1

Two constraints propagate under x ↦ x² and their constant terms vanish. They reduce the seven digit coordinates to a vector U satisfying U(x) = N(x) U(x²). The entries of N have degree at most three and its determinant is 2x⁴(1 + x + x²).

A nonzero polynomial row annihilating U stays nonzero after multiplication by N. Each even or odd coefficient section of the product annihilates U and has degree bound floor((D + 3)/2) when the original row has bound D. This lowers every bound above three. The twenty coefficient tests for rows of degree at most three have determinant −98304, which excludes the remaining relations. For the residue-class section operation, see Chyzak, Dreyfus, Dumas and Mezzarobba, arXiv:1612.05518v2, §4, Lemma 4.1. https://arxiv.org/pdf/1612.05518v2

The same coefficient splitting modulo sixteen transfers independence to U(x^16). The first five observation rows have determinant 6 at x = 1, so the first five dilations of F are independent. The six rows used for the cofactor operator give the relation of order five.

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.HasHomogeneousMahlerOrder`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.ding_q5_modulus_two`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.homogeneousMahlerOrders`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.modulusTwoOperator`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/MahlerOrder.modulusTwoSeries`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/KernelRank](KernelRank.md)
