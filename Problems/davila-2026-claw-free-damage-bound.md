---
slug: davila-2026-claw-free-damage-bound
bibkey: davila2026zombiedamage
doi: 10.48550/arXiv.2607.16382
url: https://arxiv.org/html/2607.16382v1#Thmtheorem22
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

## Counterexample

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

## Evidence

Lean checks the finite graph and orbit certificates and proves both bounds
by induction on play in the Conjecture 21 game model.
[Lean refutation](../D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.lean) ·
[Game model](../D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.lean) ·
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/44916)

The 69 reachable pairs of current robber position and accumulated scored
set under the stationary strategy have maximum score three. This finite
enumeration describes that strategy. The ordinary damage bound follows
from the play invariant.

## ASSUMED-UNVERIFIED

Historical priority beyond the bounded literature search remains unverified.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/44916)
