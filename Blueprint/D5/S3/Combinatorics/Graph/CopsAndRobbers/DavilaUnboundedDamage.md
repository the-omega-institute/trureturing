# Full zombie damage in a claw-free cyclic family

## Abstract

A family of claw-free graphs has full zombie damage and ordinary damage between one and three.

**Theorem 1.1 (Full zombie damage with bounded ordinary damage).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Randy Davila (2026). *The Zombie Damage Number of a Graph*. DOI: [10.48550/arXiv.2607.16382](https://doi.org/10.48550/arXiv.2607.16382). URL: <https://arxiv.org/abs/2607.16382>.

*Commentary.*

For each natural number B there is a finite connected claw-free simple graph of order 5(B + 2). Its zombie damage equals its order and strictly exceeds B times its ordinary damage, which is between one and three. Both games score the departure vertex of a robber move or pass after a noncapturing pursuer turn. Each vertex scores at most once.

For every m at least two, start with the cycle of order 5m and make the vertices with residues 0 and 4 modulo five a clique. The cycle gives connectivity. Every vertex outside the clique has two neighbors, and every clique vertex has at most one neighbor outside the clique. These properties rule out an induced claw.

At every vertex i, the vertex two steps ahead is distinct and nonadjacent, with i + 1 as the unique common neighbor. The survivor starts two steps ahead of the zombie and advances one edge each round. The zombie must take the midpoint, and the survivor restores the gap. This play scores all 5m vertices.

A cop at 0 captures whenever possible and otherwise waits. Every clique vertex is within capture range, so scored departures remain within a single block of at most three vertices outside the clique. For any cop start, the robber can start two cycle steps ahead and pass on the first round, scoring at least one vertex. Thus ordinary damage is between one and three, and m equal to B + 2 gives zombie damage greater than 3B.

For every r at least three, an induced star with r leaves contains an induced claw on its center and three leaves. The same witnesses therefore belong to every class in Davila’s definition of c_r. Given any real threshold, choose a natural multiplier above it. Dividing by positive ordinary damage gives a ratio above the multiplier and hence above the threshold. Thus each c_r is +∞.

**Remark 1.2 (Chen’s unboundedness result).**

$$
c_{r}=+\infty
$$

*Citation.* Gerald Chen (2026). *Zombie Damage Can Exceed Four Times the Damage on Claw-Free Graphs: A Disproof of Conjecture 22 of Davila's The Zombie Damage Number of a Graph*. DOI: [10.5281/zenodo.25218172](https://doi.org/10.5281/zenodo.25218172). URL: <https://zenodo.org/doi/10.5281/zenodo.25218172>.

*Commentary.*

Section 4, Theorem 8 gives a graph of order 2m + 2 for each m at least two. It consists of two disjoint m-cliques and two nonadjacent apexes joined to both cliques. Its ordinary damage is one and its zombie damage is at least m + 1. The survivor responds to multiple shortest-path choices by alternating between apexes and clique vertices. Section 5 deduces that every c_r is infinite for r at least three. The cyclic construction above gives an alternative formal proof of that consequence using the unique midpoint to force zombie moves and the stationary cop to confine scored ordinary departures to one region.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.result`
- Dependency: [D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation](DavilaClawFreeRefutation.md)
