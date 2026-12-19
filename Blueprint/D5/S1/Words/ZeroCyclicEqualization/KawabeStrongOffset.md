# Strong offset with positive gap overlap

## Abstract

An extremal height with no common one yields the first upper product for the literal minimum cost.

**Theorem 1.1 (Strong offset with positive gap overlap).**

$$zeroCyclicCost\left(u, v\right) \leq (n - w - 1) \cdot (w - 1)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/KawabeStrongOffset.zeroCyclicCost_le_no_common_at_extremum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

Let n and w be positive and u and v have length n and weight w. Assume either every minimum-height position has at least one zero bit or every maximum-height position has at least one zero bit. Height uses the inclusive prefix-count difference. The right side uses natural subtraction and is included in WithTop of the naturals. A strongly connected offset with positive overlap reduces the total positive demand and gives this bound.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeStrongOffset.zeroCyclicCost_le_no_common_at_extremum`
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeCost](KawabeCost.md)
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeCutCoordinates](KawabeCutCoordinates.md)
