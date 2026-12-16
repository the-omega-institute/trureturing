# Davila’s Problem 23

## Abstract

The zombie-to-ordinary damage ratios are unbounded on finite connected claw-free graphs.

**Theorem 1.1 (Unbounded damage ratios on claw-free graphs).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.result` (`✓ std3`). ∎

*Resolves.* `Problems/davila-2026-unbounded-damage-ratios` (proved) by `D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"davila-2026-unbounded-damage-ratios","declaration_gid":"D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Randy Davila (2026). *The Zombie Damage Number of a Graph*. DOI: [10.48550/arXiv.2607.16382](https://doi.org/10.48550/arXiv.2607.16382). URL: <https://arxiv.org/abs/2607.16382>.

*Commentary.*

For each natural number B there is a finite connected claw-free simple graph with positive ordinary damage and zombie damage strictly greater than B times ordinary damage. Both games score the departure vertex of a robber move or pass after a noncapturing pursuer turn. Each vertex scores at most once.

For every m at least two, start with the cycle of order 5m and make the vertices with residues 0 and 4 modulo five a clique. The cycle gives connectivity. Every vertex outside the clique has two neighbors, and every clique vertex has at most one neighbor outside the clique. These properties rule out an induced claw.

At every vertex i, the vertex two steps ahead is distinct and nonadjacent, with i + 1 as the unique common neighbor. The survivor starts two steps ahead of the zombie and advances one edge each round. The zombie must take the midpoint, and the survivor restores the gap. This play scores all 5m vertices.

A cop at 0 can capture throughout the clique and otherwise wait. Scored departures remain within a single block of at most three vertices outside the clique. For any cop start, the robber can start two cycle steps ahead and pass on the first round, scoring at least one vertex. Thus ordinary damage is between one and three, and m equal to B + 2 gives zombie damage greater than 3B.

For every r at least three, an induced star with r leaves contains an induced claw on its center and three leaves. The same witnesses therefore belong to every class in Davila’s definition of c_r. Given any real threshold, choose a natural multiplier above it. Dividing by positive ordinary damage gives a ratio above the multiplier and hence above the threshold. Thus each c_r is +∞.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.result`
- Dependency: [D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation](DavilaClawFreeRefutation.md)
