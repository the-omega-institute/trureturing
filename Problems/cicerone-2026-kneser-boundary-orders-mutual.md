---
slug: cicerone-2026-kneser-boundary-orders-mutual
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
---

# Mutual Kneser visibility at orders k + 7 and k + 8

## Problem

For every natural number $k\ge 60$, write $N=\binom n2$ at each
order. The greatest attainable mutual cardinality in $K(n,2)$ is
$N-k-6$ at $n=k+7$ and $N-k-7$ at $n=k+8$. The vertices are
two-element ground subsets, adjacent when disjoint. Every distinct
nonadjacent pair of selected vertices needs $k+1$ internally disjoint
shortest paths in this graph with internal vertices outside the selection.
[Definition 2.1](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

The two orders lie in the mutual branch of Problem 1. Both satisfy
$7\le n\le 2k+5$ and $k+1<B$ for $B=\binom{n-3}{2}$.
With $r=B-(k+1)$, both satisfy $n<2r+3$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1)

Cicerone's Theorem 6.8 covers $k\ge 1$ and $n\ge 2k+6$.
[Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8)

The repository theorem `mutual_below_cutoff_exact` covers $k\ge 60$
and $k+9\le n\le 2k+5$. Its instance at $n=k+9$ supplies the upper
bound after padding.
[Frozen subrange theorem](../Blueprint/D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff.md)

## Gap

A pair of distinct nonadjacent vertices has union a ground triple.
The mutual rule requires at least $k+1$ disjoint omitted pairs for
each triple containing at least two selected pairs. Both orders
require a sharp upper bound and an attaining selection.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1) · [Lemma 6.5](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem5)

## Route

Thin a larger selection to $n-2$ omissions. Through each vertex
there are either two selected pairs, or a unique selected pair with
all omissions incident to the vertex. In the latter case the other
endpoint and a third ground vertex give a second selected pair.
The resulting active triples force each omitted degree to be at
most $n-2-(k+1)$. Add isolated ground vertices until order $k+9$.
The old part of a padded triple extends to an old triple with the
same internal omissions by avoiding the closed neighborhoods of
its vertices. Its disjoint omissions also avoid the padded triple.
The maximum at order $k+9$ requires at least $k+7$ omissions.

At $n=k+7$ omit a full star. Its center lies in no active triple,
and each triple of leaves meets three omissions. At $n=k+8$ omit
a spanning path. Any triple meets at most six edges of the path.
The original shortest-path predicates follow from the disjoint
omission counts.

## Falsifier

A mutual selection larger than the stated maximum at either order
would contradict the upper bound. An active triple with fewer
than $k+1$ disjoint omissions would invalidate the corresponding
star or path witness.

## Evidence

- `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_seven_exact`
- `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_eight_exact`

Each declaration states `IsGreatest` for the set of attainable
cardinalities under `MutualShortest`.

## Triage

Tier 1. The two statements quantify over every $k\ge 60$.
[Issue #45072](https://github.com/the-omega-institute/trureturing/issues/45072)

## ASSUMED-UNVERIFIED

Literature priority outside the bounded search for these orders
remains unverified.
[Issue #45072](https://github.com/the-omega-institute/trureturing/issues/45072)
