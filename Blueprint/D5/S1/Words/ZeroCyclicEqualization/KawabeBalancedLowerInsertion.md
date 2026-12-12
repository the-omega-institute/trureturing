# Literal balanced lower family

## Abstract

A balanced pair attains the quadratic quarter-square bound for every length at least four.

**Theorem 1.1 (Literal balanced lower family).**

$$(\exists u, v, (weight\left(u\right) = w \land weight\left(v\right) = w \land zeroCyclicCost\left(u, v\right) = \left\lfloor\frac{(n - 2)^{2}}{4}\right\rfloor \land 0 < \left\lfloor\frac{(n - 2)^{2}}{4}\right\rfloor))$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/KawabeBalancedLowerInsertion.balanced_lower` (`✓ std3`). ∎

*Citation.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

Let n≥4, p be natural division of n by two, and w=n−p. The existentially quantified words belong to Fin n → Bool. The cost is the minimum over actual common zero insertion vectors and cyclic rotations of their expanded words. The cost value on the right is the natural quarter-square quantity coerced into WithTop of the naturals. It is positive. The attaining integral vector translates to a literal insertion vector and the flow inequality holds for every feasible common vector.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeBalancedLowerInsertion.balanced_lower`
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeBalancedLowerFamily](KawabeBalancedLowerFamily.md)
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeCost](KawabeCost.md)
