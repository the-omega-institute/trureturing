# Common insertion as integral flow

## Abstract

A literal simultaneous zero insertion vector equalizes the two words exactly when an aligned integral balance is satisfied.

**Theorem 1.1 (Common insertion as integral flow).**

$$(Equalizes\left(u, v, x\right)) \iff ((\exists r, (Feasible\left(alignedGraph\left(w, u, v, r\right), alignedDemand\left(u, v, r\right), x\right))))$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/KawabeInsertionFlow.equalizes_iff_feasible` (`✓ std3`). ∎

*Citation.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

Let u and v have the same positive weight w. The vector x maps Fin n to the natural numbers, and its integer-valued version is used in the feasible-flow predicate. Equalizes expands both words using x, appending x(t) zeros after original position t in both, and requires a cyclic rotation. The offset r lies in Fin w. In the aligned graph, each original position labels one edge and each coordinate of x is the flow on that edge. The aligned demand is the difference of the rotated original zero-gap counts.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeInsertionFlow.equalizes_iff_feasible`
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeResidualPotential](KawabeResidualPotential.md)
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeSourceWord](KawabeSourceWord.md)
