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

Conjecture 22 asked for the bound $c_3\le 4$. Its finite counterexample leaves
open whether a larger constant could bound the ratio uniformly over all
finite connected claw-free graphs.

## Gap

The finiteness question is global over the graph class. For every integer
$r\ge3$ and every real threshold $T$, it suffices to exhibit a finite
connected simple graph $G$ with no induced $K_{1,r}$, with
$\operatorname{dmg}(G)>0$, and with
$\operatorname{zdmg}(G)/\operatorname{dmg}(G)>T$.

## Route

For each natural $B$ there is a finite connected claw-free graph $G$ with
$0<\operatorname{dmg}(G)$ and
$B\operatorname{dmg}(G)<\operatorname{zdmg}(G)$. Start with the cycle of
order $5m$ for $m=B+2$ and join the vertices with residue $0$ or $4$ modulo
five into a clique. The survivor maintains a two-step lead, forcing each
zombie move to the unique midpoint and scoring all $5m$ vertices. A cop at
$0$ captures in the clique and otherwise waits, confining scored departures
to one block of at most three vertices. Against any cop start the robber
can start two steps ahead and pass on the first turn, so
$1\le\operatorname{dmg}(G)\le3$. The score counts each departure vertex
once after a noncapturing pursuer turn and a completed evader move or pass.
[Lean theorem](../D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.lean) ·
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

Theorem. The finite connected claw-free family settles all the finiteness
questions in Problem 23.

## ASSUMED-UNVERIFIED

The resolution uses the finite connected simple-graph conventions and the
two damage games of Section 2.
