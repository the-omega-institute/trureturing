---
slug: cicerone-2026-kneser-small-fault-mutual
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
---

# The mutual Kneser visibility maximum below the order cutoff

## Problem

For natural numbers $k,n$ with $k+9\le n\le 2k+5$, the greatest
attainable mutual cardinality in the original $K(n,2)$ is $\binom n2-k-7$.
The vertices are the two-element ground subsets, adjacent when disjoint.
Each distinct nonadjacent pair with both endpoints selected must have
$k+1$ internally disjoint shortest paths whose internal vertices lie
outside the selection.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Definition 2.1](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

The order inequalities imply $k\ge4$. The previously uncovered part
has $4\le k\le59$. The theorem
`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff.mutual_below_cutoff_exact`
already gives the same value for $k\ge60$ on these orders. In the paper,
Theorem 6.8 starts at $n=2k+6$.
[Issue #45075](https://github.com/the-omega-institute/trureturing/issues/45075) · [Earlier result](https://github.com/the-omega-institute/trureturing/pull/45063) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8)

## Gap

A distinct nonadjacent pair has union a ground triple. The usable middle
vertices of its original shortest paths are precisely the omitted ground
pairs disjoint from that triple. A triple is subject to the mutual rule
when it contains at least two selected pairs. It then needs at least
$k+1$ disjoint omissions.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1) · [Lemma 6.5](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem5)

## Route

Thin a putative larger mutual selection to exactly $m=k+6$ omissions.
View the omissions as edges of a simple graph on the $n$ ground points.
The conditions $m\ge10$, $m+3\le n$ and $n+7\le2m$ force a triple that
spans at most one edge and meets at least six. It contains at least two
selected pairs and leaves at most $k$ disjoint omissions.

If every triple spanning at most one edge met at most five, two
nonneighbors of each vertex would give a degree cap of five, and a
common nonneighbor of each pair would bound the pair's degree sum by
five plus its adjacency indicator. Degrees four and five would each
give fewer than ten edges. Two adjacent degree-three vertices would
confine positive degree to at most six vertices. At a degree-three
vertex, a degree-two nonneighbor would bound the total degree by
fifteen, while the absence of such a nonneighbor would bound it by
$n+5$. These bounds contradict the edge count or degree excess. The
remaining degree cap of two forces at least seven degree-two vertices.
Three of them are independent and meet six edges.

For attainment, omit the $k+7$ consecutive edges of a path on $k+8$
ground points. Every triple meets at most six path edges, leaving at
least $k+1$ disjoint omissions.

## Falsifier

A mutual selection of size $\binom n2-k-6$ would contradict the upper
bound. A ground triple meeting more than six edges of the omitted
path would contradict the attainment count.

## Evidence

`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySmallFault.mutual_small_fault_exact`
asserts `IsGreatest` on the attainable cardinalities under
`MutualShortest`. At $k=4$ and $n=13$ the maximum is $67$.

## Triage

Tier 1. The result settles the stated interval of Problem 1 for the
mutual predicate.
[Issue #45075](https://github.com/the-omega-institute/trureturing/issues/45075)

## ASSUMED-UNVERIFIED

Literature priority beyond the bounded search recorded for this
interval remains unverified.
[Issue #45075](https://github.com/the-omega-institute/trureturing/issues/45075)
