# Uniform average mixing on distinct odd prime path grids

## Abstract

Exact average mixing on Cartesian products of paths with distinct odd prime denominators.

**Theorem 1.1 (One positive-time law for the native grid).**

$$\begin{aligned}\forall p, q, n, m \in \mathbb{N}, (\operatorname{Prime}\left(p\right) \land \operatorname{Prime}\left(q\right) \land \operatorname{Odd}\left(p\right) \land \operatorname{Odd}\left(q\right) \land p \neq q\\\quad \land n = p - 1 \land m = q - 1)\\\longrightarrow \exists k \in \mathbb{N}, \exists t, w: \operatorname{Fin}\left(k\right) \to \mathbb{R},\\\quad 1 \leq k \leq \left(1 + \left\lfloor\frac{n^{2}}{4}\right\rfloor\right) \cdot \left(1 + \left\lfloor\frac{m^{2}}{4}\right\rfloor\right) \land \operatorname{Injective}\left(t\right)\\\quad \land (\forall j \in \operatorname{Fin}\left(k\right), t_{j} > 0 \land w_{j} > 0) \land \sum_{j \in \operatorname{Fin}\left(k\right)} w_{j} = 1\\\quad \land (\forall r, s \in \operatorname{Fin}\left(n\right), c, d \in \operatorname{Fin}\left(m\right),\\\qquad \sum_{j \in \operatorname{Fin}\left(k\right)} w_{j} \operatorname{cos}\left((\left(\lambda_{n}\right)\left(r\right) - \left(\lambda_{n}\right)\left(s\right)) t_{j}\right) \operatorname{cos}\left((\left(\lambda_{m}\right)\left(c\right) - \left(\lambda_{m}\right)\left(d\right)) t_{j}\right) = \left(T_{n}\right)\left(r, s\right) \cdot \left(T_{m}\right)\left(c, d\right))\\\quad \land (\forall u, v \in \operatorname{Fin}\left(n\right) \times \operatorname{Fin}\left(m\right), \sum_{j \in \operatorname{Fin}\left(k\right)} w_{j} \left|(\exp( i t_{j} A_{n,m}))_{u,v}\right|^{2} = \frac{1}{n \cdot m})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimeGridMixing.distinct_odd_prime_native_uniform_mixing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct odd primes p and q, set n = p − 1 and m = q − 1. The matrix A is the complex adjacency of the Cartesian graph product Pₙ □ Pₘ. For a path of size K the modes r in Fin K have eigenvalues λ_K(r) = 2 cos(π(val(r)+1)/(K+1)). The target T_K(r,s) is 1 when r = s, −1/K for distinct indices of the same parity, and 0 for opposite parities.

The same finite probability law on distinct strictly positive times satisfies every ordered product cosine moment and every native matrix entry equation. Natural-number division gives the displayed support cap. The ordered mode pairs include diagonal pairs, and u and v range independently over all vertices.

`D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimePhaseRelations.closure_positive_primeGridOrbit` gives the equal-product phase constraint. The shared rotation law has this support and supplies both marginal targets and their joint moments. On the support, the centered joint moment vector has barycenter zero. Intrinsic-interior transfer puts the uncentered target in the convex hull of the strictly positive-time readouts.

`D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveTimeConvexity.exists_positive_time_law_of_mem_convexHull` extracts strictly positive weights on distinct times. The two signed even-mode families have (n/2)² and (m/2)² coordinates. Their two marginal families and all cross products require at most one plus the sum of these three coordinate counts. The path gap representation restores every ordered full-spectrum pair.

`D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.uniform_cartesian_average_of_product_moments` gives the entry equation after identifying the native Cartesian adjacency.

This supplies an infinite graph family for Viren’s question on uniform average mixing. [Viren, §7, fourth question](https://arxiv.org/html/2612.12347v1#S7.p3.1)

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.uniform_cartesian_average_of_product_moments`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimeGridMixing.distinct_odd_prime_native_uniform_mixing`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimePhaseRelations.closure_positive_primeGridOrbit`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveTimeConvexity.exists_positive_time_law_of_mem_convexHull`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/GraphSpectra](../CompleteGraphProducts/GraphSpectra.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing](CartesianUniformMixing.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimePhaseRelations](DistinctPrimePhaseRelations.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw](SharedProductPhaseLaw.md)
