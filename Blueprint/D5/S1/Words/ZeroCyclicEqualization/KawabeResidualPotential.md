# Extremal potentials and common-one heights

## Abstract

A full-range unit potential bounds common-one heights and constrains possible closing edges.

**Theorem 1.1 (Extremal potentials and common-one heights).**

$$\lvert height\left(u, v, z\right) - height\left(u, v, a\right) \rvert \leq 1 \land (\forall close, (((tail\left(G, close\right) = b) \implies (((head\left(G, close\right) = s) \implies (height\left(u, v, z\right) = height\left(u, v, a\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ZeroCyclicEqualization/KawabeResidualPotential.commonOne_heights_of_extremal_potential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haruyuki Kawabe (2026). *Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words*. DOI: [10.48550/arXiv.2612.05172](https://doi.org/10.48550/arXiv.2612.05172). URL: <https://arxiv.org/abs/2612.05172v1>.

*Commentary.*

For words u and v of length n and weight k+1, let G be the position-labelled graph at the given natural shift, assumed strongly connected. Let phi be a unit integer potential on Fin (k+1) with phi(b)−phi(s)=k. Both words have a one at a and z. The first inequality follows from an extremal Hamiltonian path selecting distinct gaps. For each original position close, an edge from b to s would close this path and force the two common-one heights to coincide.

## References

- Truth anchor: `D5/S1/Words/ZeroCyclicEqualization/KawabeResidualPotential.commonOne_heights_of_extremal_potential`
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/IntegralResidualPotential](IntegralResidualPotential.md)
- Dependency: [D5/S1/Words/ZeroCyclicEqualization/KawabeCyclicGapOrder](KawabeCyclicGapOrder.md)
