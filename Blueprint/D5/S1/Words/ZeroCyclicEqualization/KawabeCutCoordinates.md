# Cyclic cut coordinates

## Abstract

When total weights agree, changing the cyclic cut translates the inclusive prefix height by its value at the cut.

**Theorem 1.1 (Cyclic cut coordinates).**

$$height\left(cutWord\left(c, u\right), cutWord\left(c, v\right), t\right) = height\left(u, v, cutPosition\left(c, t\right)\right) - height\left(u, v, c\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/KawabeCutCoordinates.height_cutWord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

Let n be positive and u and v be binary words on Fin n of equal weight. The cut c and the new position t belong to Fin n. The cutPosition map sends the new position to its original coordinate. Equal total weights ensure that the prefix-count difference agrees across the wrap, which gives the translated height.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeCutCoordinates.height_cutWord`
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeInsertionFlow](KawabeInsertionFlow.md)
