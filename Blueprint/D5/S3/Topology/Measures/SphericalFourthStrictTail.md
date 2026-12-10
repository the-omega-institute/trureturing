# Strict coordinate tails at fixed fourth moment

## Abstract

Strict coordinate tails at fixed fourth moment

**Theorem 1.1 (The strict tail is the supremum of the closed optima from above).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthStrictTail.isLUB_strict_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthStrictTail.isLUB_strict_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

Fix a coordinate i in positive dimension d, a threshold 0 < t ≤ 1, and a scaled fourth moment c in [1/d, 1]. Among permutation-invariant probability laws on the real unit sphere with d E[Xᵢ⁴] = c, the least upper bound of μ{Xᵢ² > t} is the supremum of zero and the sharp closed probabilities at thresholds u in (t, 1]. In dimension one the moment interval consists of c = 1. At t = 1 the strict probability is zero for every law.

For a fixed law and t < 1, the closed events at thresholds t + (1 − t)/(n + 1) increase to the strict event. Continuity from below bounds its probability by the supremum of the closed optima. In the other direction, sharp_closed_tail supplies a mixture of two signed-permutation orbit laws at the same moment for each u > t. Its closed probability at u is a lower bound for its strict probability at t.

For Quantum Geometry §12.4, take d = 3, c = 3/5, and t = 1/2. Every closed threshold u in (1/2, 1] permits at most one counted coordinate. At u = 3/5, the moment lies on the closed constant-count segment, and the orbit mixture realizes probability 1/3 there. Its strict probability at t = 1/2 reaches the same upper bound. The closed event at t = 1/2 has maximum probability 3/5.

## References

- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthStrictTail.isLUB_strict_tail`
- Dependency: [D5/S3/Topology/Measures/SphericalFourthTail](SphericalFourthTail.md)
