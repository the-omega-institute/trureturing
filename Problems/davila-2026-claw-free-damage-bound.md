---
slug: davila-2026-claw-free-damage-bound
bibkey: davila2026zombiedamage
doi: 10.48550/arXiv.2607.16382
url: https://arxiv.org/abs/2607.16382
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation
---

# Davila’s claw-free damage conjecture

## Problem

Conjecture 22 asserts that every finite connected claw-free simple graph
satisfies $\operatorname{zdmg}(G)\le 4\operatorname{dmg}(G)$. Both damage
numbers count distinct vertices from which the evader completes a turn after
a noncapturing pursuer move. The evader may pass. The ordinary cop may pass
and the zombie at a distinct vertex must traverse a distance-decreasing edge.
[Conjecture 22](https://arxiv.org/html/2607.16382v1#Thmtheorem22) ·
[Game definitions](https://arxiv.org/pdf/2607.16382v1#page=4)

## Motivation

The zombie must pursue along a shortest path, whereas an ordinary cop may
wait. Conjecture 22 asks whether claw-freeness bounds the resulting damage
gap by a factor of four.

## Gap

The bound must hold against every finite connected claw-free simple graph
under the same payoff and move rules. It suffices to find one graph with
zombie damage strictly greater than four times ordinary damage.

## Route

Add the clique on $\{0,4,5,9,10,14\}$ to the cycle on $\mathbb Z/15\mathbb Z$.
The result has 27 edges. Vertices outside the clique have degree two. A clique
vertex has at most one neighbor outside the clique, so it cannot have three
pairwise nonadjacent neighbors.

For each $i$, vertices $i$ and $i+2$ are nonadjacent and have unique common
neighbor $i+1$. The survivor starts two steps ahead of the zombie and advances
one step each round. Every legal zombie strategy is forced to advance to the
midpoint, preserving the gap. All fifteen vertices score in the first fifteen
rounds.

The ordinary cop stays at $0$ except to capture. The clique is within capture
range and its complement has three components of order three. A surviving
robber can score only within the component where it started. This gives
$\operatorname{zdmg}(G)=15$ and $\operatorname{dmg}(G)\le 3$.

## Falsifier

The graph above violates the conjectured inequality because
$15 > 4\cdot 3$. The ordinary bound is an upper bound, which is enough for
the strict inequality.

## Evidence

Chen’s Section 2, Theorem 5 gives a nine-vertex refutation using a hexagon,
a triangle attached along one edge, and a two-edge pendant path. It proves
zombie damage nine and ordinary damage at most two, with equality for
ordinary damage in the appendix. Section 4, Theorem 8 establishes the
unbounded ratio using two cliques and two apexes, and Section 5 deduces the
answer to Problem 23. The fifteen-vertex formal refutation is a different
graph whose cyclic strategy visits every vertex with a fixed two-step gap.
[Chen’s preprint](../Library/GraphMetrics/chen2026zombiedamage.md)

Lean checks the finite graph and orbit certificates and proves both bounds
by induction on play in the Conjecture 21 game model.
[Lean refutation](../D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.lean) ·
[Game model](../D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.lean) ·
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/44916)

The 69 reachable pairs of current robber position and accumulated scored
set under the stationary strategy have maximum score three. This finite
enumeration describes that strategy. The ordinary damage bound follows
from the play invariant.

## Triage

The conjecture is refuted by the stated fifteen-vertex graph.

## ASSUMED-UNVERIFIED

Historical priority beyond the bounded literature search remains unverified.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/44916)
