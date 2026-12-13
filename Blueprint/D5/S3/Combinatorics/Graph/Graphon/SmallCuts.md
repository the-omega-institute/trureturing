# Small connected cut sides

## Abstract

A spanning tree certificate controls the probability that the early graph on the small side is connected.

Let μ be a probability law on outcomes, and let the three-valued pair-status functions Z be independent over the unordered pairs of the ambient finite vertex type. Let G₁ be their stage-one cut graph, which uses status zero on distinct pairs. Fix any finite subset A with j vertices.

**Theorem 1.1 (Small connected cut sides).**

$$\begin{aligned}j=|A| \ge 2, \forall u \neq v, \mu(Z_{uv}=0) \le p\\\implies \mu(Conn(G_1[A])) \le j^{j-2} p^{j-1}.\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Graphon/SmallCuts.induced_connected_prob_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A spanning tree certificate controls the probability that the early graph on the small side is connected. The external-neighbor event uses disjoint pair coordinates to obtain its joint bound with internal connectivity.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Graphon/SmallCuts.induced_connected_prob_le`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/CayleyCode](../CayleyColoring/CayleyCode.md)
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/PairArrivals](PairArrivals.md)
