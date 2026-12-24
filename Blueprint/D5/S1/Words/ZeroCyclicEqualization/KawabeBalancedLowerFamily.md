# Exact integral lower-family cost

## Abstract

The explicit two-parameter word family has an exact integral minimum across all offset graphs.

**Theorem 1.1 (Exact integral lower-family cost).**

$$(\forall shift, f, (((Feasible\left(graph\left(p, w, shift\right), offsetDemand\left(p, w, shift\right), f\right)) \implies ((p - 1) \cdot (w - 1) \leq cost\left(f\right))))) \land Feasible\left(graph\left(p, w, 1\right), offsetDemand\left(p, w, 1\right), attainingVector\left(p, w\right)\right) \land cost\left(attainingVector\left(p, w\right)\right) = (p - 1) \cdot (w - 1) \land 0 < (p - 1) \cdot (w - 1)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/KawabeBalancedLowerFamily.exact_minimum` (`✓ std3`). ∎

*Citation.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

Let p,w≥2 be the zero count and weight. The word pair is the family in Kawabe Lemma 6.1, with the first word consisting of p−1 zeros, one, zero, and w−1 ones, and the second of p zeros followed by w ones. The integral lower bound ranges over every natural shift and every integer flow on Fin (p+w) satisfying its aligned demand. The particular vector attainingVector is feasible for shift one and has the displayed positive cost. All products in the displayed flow law are computed over the integers.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeBalancedLowerFamily.exact_minimum`
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeResidualPotential](KawabeResidualPotential.md)
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeSourceWord](KawabeSourceWord.md)
