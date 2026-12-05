# Upper bound when both extrema have common ones

## Abstract

Residual-potential slack gives the second upper product.

**Theorem 1.1 (Upper bound when both extrema have common ones).**

$$zeroCyclicCost\left(u, v\right) \leq (n - w) \cdot (w - 2)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/KawabeCommonExtremaUpper.zeroCyclicCost_le_of_common_extrema` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

Let n be positive, w≥2, and let u and v be distinct binary words on Fin n of equal weight w. Let a be a minimum of the inclusive height and z a maximum, with both bits equal to one at each of a and z. The bound uses natural subtraction and is included in WithTop of the naturals. A short potential range already suffices. At full range the extremal Hamiltonian order and mismatch count force slack at least n−w.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeCommonExtremaUpper.zeroCyclicCost_le_of_common_extrema`
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeHeightRangeOne](KawabeHeightRangeOne.md)
