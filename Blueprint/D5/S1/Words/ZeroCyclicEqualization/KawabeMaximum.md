# The Worst-Case Cost of Zero-Cyclic Equalization

## Abstract

An exact maximum for the cost of simultaneous zero insertion.

**Definition 1.1 (Worst-case minimum cost).**

$$\forall n \in \mathbb{N},\; \left(M_{0}\right)\left(n\right) = \max_{u,v \in \{0,1\}^{n}, weight\left(u\right) = weight\left(v\right)} zeroCyclicCost\left(u, v\right)$$

*Formalization.* `D5/S1/Words/ZeroCyclicEqualization/KawabeMaximum.worstCaseCost` (`✓ std3`).

*Citation.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

The word positions are Fin n and the letters are Boolean. At each original position t the same natural number of zeros is appended to the original bit in each word. The sum of these numbers is the insertion cost. A vector equalizes the words when one expanded word is a cyclic rotation of the other. The minimum ranges over all common vectors that equalize the words. The maximum ranges over all pairs of length n with the same number of ones.

**Theorem 1.2 (Exact value at every positive length).**

$$\forall n \in \mathbb{N},\; 0 < n \implies \left(M_{0}\right)\left(n\right) = \left\lfloor\frac{(n - 2)^{2}}{4}\right\rfloor$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/KawabeMaximum.worstCase_zeroCyclicCost` (`✓ std3`). ∎

*Resolves.* `Problems/kawabe-2026-zero-cyclic-equalization` (proved) by `D5/S1/Words/ZeroCyclicEqualization/KawabeMaximum.worstCase_zeroCyclicCost`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kawabe-2026-zero-cyclic-equalization","declaration_gid":"D5/S1/Words/ZeroCyclicEqualization/KawabeMaximum.worstCase_zeroCyclicCost","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

Kawabe asks in section 8, page 16, “Determining the lower-order terms in M₀(n), or finding an exact formula, remains open.” Let p count zeros and w count ones. The cost is zero for identical words, for p ≤ 1, or for w ≤ 1. For distinct words with p and w at least two, the height at a position is the first word's prefix count of ones minus the second's, including the current position. A common one is a position where both words have a one. If no minimum-height position has a common one, or no maximum-height position has a common one, gap overlap gives the upper bound (p − 1)(w − 1). If at least one minimum-height position and at least one maximum-height position each have a common one, residual-potential slack gives the upper bound p(w − 2). Both products have factors summing to n − 2. For n at least four, set p to the floor of n/2 and w to n − p. The words 0^(p−1)101^(w−1) and 0^p1^w reach the bound. Their common vector inserts p − 1 zeros at original positions p through p + w − 2, inclusive, and zero elsewhere. Reading the second expansion from offset L − p, where L is the expanded length, gives the first. Every feasible vector for this pair costs at least (p − 1)(w − 1). The maximum is zero at lengths one, two and three. Subtraction and squaring on the right are over the integers before division, including at length one.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeMaximum.worstCaseCost`
- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeMaximum.worstCase_zeroCyclicCost`
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeBalancedLowerInsertion](KawabeBalancedLowerInsertion.md)
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeCommonExtremaUpper](KawabeCommonExtremaUpper.md)
