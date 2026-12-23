# Cyclic gap selections and common-one heights

## Abstract

Distinct selected zero gaps bound the change of prefix-count difference at common ones.

**Theorem 1.1 (Cyclic gap selections and common-one heights).**

$$\lvert height\left(u, v, b\right) - height\left(u, v, a\right) \rvert \leq w - \lvert T \rvert$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/KawabeCyclicGapOrder.commonOne_height_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

Let u and v be binary words on Fin n, each with positive weight w. The selected positions T have injective gap indices in both words. At a and b both bits are one. Height is the inclusive prefix-count difference. The right side is natural subtraction followed by the integer cast. This estimates the variation at common ones directly from the number of unused gaps.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeCyclicGapOrder.commonOne_height_bound`
- Dependency: [D5/S1/Words/AssociatedMersenne/CircularWords](../AssociatedMersenne/CircularWords.md)
