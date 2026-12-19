# The least cost and its attainment

## Abstract

The minimum of a natural-cost predicate has a finite value exactly when that value is attained and least.

**Theorem 1.1 (The least cost and its attainment).**

$$(minimumCost\left(P\right) = c) \iff (P\left(c\right) \land (\forall d, (((P\left(d\right)) \implies (c \leq d)))))$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/KawabeCost.minimumCost_eq_coe_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

Let P be a predicate on the natural numbers and c a natural number. The minimum cost is valued in WithTop of the naturals, using infinity when no cost is feasible. The left-hand c is coerced into that carrier, and d ranges over natural numbers. Applying this fact to the feasible common insertion costs gives a literal attaining vector.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeCost.minimumCost_eq_coe_iff`
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeInsertionFlow](KawabeInsertionFlow.md)
