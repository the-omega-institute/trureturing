# Optimal integral flow and residual potential

## Abstract

An optimal integral flow on a strongly connected finite labelled graph admits a normalized unit potential.

**Theorem 1.1 (Optimal integral flow and residual potential).**

$$(\exists dist, phi, s, (ShortestCosts\left(G, f, root, dist\right) \land (\forall v, (phi\left(v\right) = dist\left(v\right) - dist\left(s\right))) \land phi\left(s\right) = 0 \land (\forall v, (0 \leq phi\left(v\right) \land phi\left(v\right) \leq \lvert V \rvert - 1)) \land UnitPotential\left(G, phi\right) \land (\forall e, (((0 < f\left(e\right)) \implies (phi\left(head\left(G, e\right)\right) - phi\left(tail\left(G, e\right)\right) = 1)))) \land cost\left(f\right) = \sum_{v} d\left(v\right) \cdot phi\left(v\right)))$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/IntegralResidualPotential.optimal_potential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

Let G have finite decidable vertex and edge types V and E and be strongly connected. Let d be an integer balance and f an optimal integer flow with balance d. Fix a root vertex. The functions dist and phi map V to the integers and s is a vertex. ShortestCosts records residual distances, with forward arcs of cost one and reverse arcs of cost minus one when the flow is positive. UnitPotential bounds head minus tail by one along every labelled edge. The normalized potential has range at most |V|−1, is tight on positive-flow edges, and its demand pairing equals the flow cost.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/IntegralResidualPotential.optimal_potential`
