---
slug: davila-2026-unbounded-damage-ratios
bibkey: davila2026zombiedamage
doi: 10.48550/arXiv.2607.16382
url: https://arxiv.org/abs/2607.16382
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.result
---

# Davila’s unbounded damage ratios

## Problem

For each integer $r\ge 3$, let $c_r$ be the supremum of
$\operatorname{zdmg}(G)/\operatorname{dmg}(G)$ over finite connected graphs
with positive ordinary damage and with no induced $K_{1,r}$. Problem 23 asks
whether these suprema are finite and asks for bounds or asymptotic growth if
they are finite.
[Problem 23](https://arxiv.org/html/2607.16382v1#Thmtheorem23)

## Motivation

Conjecture 22 asked for the bound $c_3\le 4$. Chen’s Section 2, Theorem 5
refutes that bound with a nine-vertex claw-free graph of zombie damage nine
and ordinary damage at most two. The fifteen-vertex formal refutation uses
a cycle with a clique added at six vertices.
[Chen’s preprint](../Library/GraphMetrics/chen2026zombiedamage.md)

## Gap

Chen’s Section 4, Theorem 8 establishes unboundedness on claw-free graphs.
For each $m\ge2$, his graph has two disjoint $m$-cliques and two nonadjacent
apexes joined to every vertex of both cliques. It has
$\operatorname{dmg}(H_m)=1$ and $\operatorname{zdmg}(H_m)\ge m+1$.
The survivor responds to multiple shortest-path choices by alternating
between apexes and clique vertices. Section 5 deduces $c_r=+\infty$ for every
$r\ge3$.
[Chen’s preprint](../Library/GraphMetrics/chen2026zombiedamage.md)

## Route

The formal theorem gives a finite connected claw-free graph $G$ for every
natural $B$, with
$|V(G)|=\operatorname{zdmg}(G)=5(B+2)$,
$1\le\operatorname{dmg}(G)\le3$, and
$B\operatorname{dmg}(G)<\operatorname{zdmg}(G)$.
Start with the cycle of order $5m$ for $m=B+2$ and join the vertices with
residue $0$ or $4$ modulo five into a clique. The survivor maintains a
two-step lead, forcing each zombie move to the unique midpoint and scoring
all $5m$ vertices. A cop at $0$ captures whenever possible and otherwise
waits. The whole clique is within capture range, so scored departures stay
in one block of at most three vertices. Against any cop start the robber
can start two steps ahead and pass on the first turn, so
$1\le\operatorname{dmg}(G)\le3$. The score counts each departure vertex
once after a noncapturing pursuer turn and a completed evader move or pass.
[Lean theorem](../D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.lean) ·
[Family preregistration and literature correction](https://github.com/the-omega-institute/trureturing/issues/44917) ·
[Game model](../D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.lean) ·
[Paper's game rules](https://arxiv.org/html/2607.16382v1#S2)

## Falsifier

A finite upper bound $T$ valid for all admissible graphs at even one fixed
$r\ge3$ would contradict the construction at a natural multiplier $B>T$.

## Evidence

Every induced $K_{1,r}$ for $r\ge3$ contains an induced claw. The same graphs
therefore occur in each class defining $c_r$. Given any real $T$, take a
natural $B>T$. Since ordinary damage is positive, division gives
$T<B<\operatorname{zdmg}(G)/\operatorname{dmg}(G)$. Thus $c_r=+\infty$ for
every $r\ge3$, with the supremum taken in the extended reals.

## Triage

Theorem. The cyclic family’s exact zombie damage and ordinary damage bounds
give an alternative formal proof of Chen’s unboundedness consequence under
the finite connected simple-graph conventions and the games in Davila’s
Section 2.

## ASSUMED-UNVERIFIED

The literature comparison is limited to the cited versions of Davila and Chen.
