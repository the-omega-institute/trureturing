# Rotations and zero-gap lists

## Abstract

The cyclic list of zero-gap counts characterizes rotation for words of positive weight.

**Theorem 1.1 (Rotations and zero-gap lists).**

$$((\exists s, (RotationBy\left(u, v, s\right)))) \iff ((\exists r, ((\forall i, (gapZeros\left(w, u, i\right) = gapZeros\left(w, v, i + r\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/KawabeSourceWord.rotation_iff_gapZeros` (`✓ std3`). ∎

*Citation.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

Let n and w be positive and let u and v be binary words of length n, both of weight w. The shift s ranges over original cyclic positions. The gap indices i and r range over Fin w, with addition taken modulo w. Each gap count records zeros after its indexed one up to the next one. Equality of shifted gap lists reconstructs the corresponding cyclic rotation.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeSourceWord.rotation_iff_gapZeros`
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeCyclicGapOrder](KawabeCyclicGapOrder.md)
