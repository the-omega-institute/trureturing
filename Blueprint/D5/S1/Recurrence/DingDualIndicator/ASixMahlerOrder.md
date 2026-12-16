# The order lower bound for Ding’s modulus-six indicator series

## Abstract

The common-dilation matrix gives a lower bound of twenty-one for Ding's modulus-six series.

**Definition 1.1 (Order over rational functions).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.HasRationalMahlerOrder`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.HasRationalMahlerOrder` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For every series A in ℚ[[x]] and every k ≥ 0, order k means that some tuple of rational functions p₀, …, pₖ with pₖ ≠ 0 gives ∑ᵢ pᵢ(x)A(x^(2ⁱ)) = 0 in ℚ((x)). Rational functions act by expansion at zero.

At common dilation 2²⁰, the three selector rows and 21 observation rows give a determinant of 58 at x = 2 modulo 101. Completeness of the polynomial relation module excludes orders through 20. Clearing a common nonzero denominator transfers that lower bound to rational functions.

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.HasRationalMahlerOrder`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/ASixRelations](ASixRelations.md)
