# Attainment of the fractional fort-cover objective

## Abstract

The all-fort fractional zero forcing infimum is an attained minimum on every finite simple graph.

**Theorem 1.1 (A feasible weighting attains the infimum).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)], \exists w \in V \to \mathbb{R},\; \operatorname{FeasibleWeight}\left(G, w\right) \land \sum_{v : V} \operatorname{w}\left(v\right) = \operatorname{fractionalZeroForcing}\left(G\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61LPAttainment.fractionalZeroForcing_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

For a finite simple graph with decidable vertex equality and adjacency, feasibility requires nonnegative real weights and total weight at least one on every fort. All-one weights are feasible because forts are nonempty. The feasible sublevel at the all-one cost N, the number of vertices, is closed by continuity of the coordinates and sums. Nonnegativity places it in the compact cube with each coordinate between zero and N.

The continuous total weight has a minimum on that nonempty sublevel. Every feasible weight outside it has greater cost. The resulting global optimum is the infimum in Lean and the minimum in Equation (2.1).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61LPAttainment.fractionalZeroForcing_attained`
- Dependency: [D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex](MojallalQuestion61Apex.md)
