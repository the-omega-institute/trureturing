# One mismatch and extreme potential endpoints

## Abstract

In the one-mismatch case, the two designated edges cannot simultaneously use both extreme endpoints of a full-range potential.

**Theorem 1.1 (One mismatch and extreme potential endpoints).**

$$\neg (tail\left(G, a\right) = b \land head\left(G, z\right) = s)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/KawabeHeightRangeOne.one_mismatch_not_both_extreme` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

Let n be positive and j≥1. Let the two words have weight j+1, r be an offset in Fin (j+1), and G be their aligned graph at r. Suppose G is strongly connected, phi is a unit integer potential with phi(b)−phi(s)=j, and no edge has tail b and head s. The set onlyOnes(v,u) of positions with a one only in v has cardinality one. Take a in onlyOnes(u,v) and z in onlyOnes(v,u). The four-edge counting argument rules out the displayed simultaneous endpoint conditions.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeHeightRangeOne.one_mismatch_not_both_extreme`
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeStrongOffset](KawabeStrongOffset.md)
