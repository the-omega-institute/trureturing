---
slug: cicerone-2026-kneser-boundary-orders-outer
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
---

# Outer Kneser visibility at orders k + 7 and k + 8

## Problem

For every natural number $k\ge 60$, write $N=\binom n2$ at each
order. The greatest attainable outer cardinality in $K(n,2)$ is
$N-k-7$ at both $n=k+7$ and $n=k+8$. The vertices are two-element
ground subsets, adjacent when disjoint. Every distinct nonadjacent
pair with at least one selected endpoint needs $k+1$ internally
disjoint shortest paths in this graph with internal vertices
outside the selection.
[Definition 2.2(ii)](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

The two orders lie in the outer branch of Problem 1. Both satisfy
$7\le n\le 2k+5$ and $k+1<B$ for $B=\binom{n-3}{2}$.
With $r=B-(k+1)$, both satisfy $n<2r+3$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1)

Cicerone's Theorem 6.8 covers $k\ge 1$ and $n\ge 2k+6$.
[Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8)

The repository theorem `outer_below_cutoff_exact` covers $k\ge 60$
and $k+9\le n\le 2k+5$. Its instance at $n=k+9$ supplies the upper
bound for order $k+7$ after padding.
[Frozen subrange theorem](../Blueprint/D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff.md)

## Gap

For an outer set, every triple containing a selected pair is active
and needs at least $k+1$ omitted pairs disjoint from it. Both orders
require a sharp upper bound and an attaining selection.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1)

## Route

At $n=k+7$, thin a larger selection to $k+6=n-1$ omissions.
More than $n-1$ pairs avoid each given vertex, so a selected pair
and that vertex give an active triple. The disjoint omissions
for that triple force the degree of the vertex in the omitted
graph to be at most five. Adding isolated ground vertices to reach
order $k+9$ preserves feasibility by completing the old part of
each padded triple without adding internal omissions. The exact
outer maximum at order $k+9$ requires at least $k+7$ omissions.
At $n=k+8$ the mutual upper bound applies because outer sets are
mutual.

Omit a spanning cycle at $n=k+7$ and a spanning path at $n=k+8$.
Each has $k+7$ edges and maximum degree two. Every triple meets at
most six edges, leaving at least $k+1$ omitted pairs disjoint
from the triple.

## Falsifier

An outer selection larger than the stated maximum at either order
would contradict the upper bound. An active triple with fewer
than $k+1$ disjoint omissions would invalidate the corresponding
cycle or path witness.

## Evidence

- `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_seven_exact`
- `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_eight_exact`

Each declaration states `IsGreatest` for the set of attainable
cardinalities under `OuterShortest`.

## Triage

Tier 1. The two statements quantify over every $k\ge 60$.
[Issue #45072](https://github.com/the-omega-institute/trureturing/issues/45072)

## ASSUMED-UNVERIFIED

Literature priority outside the bounded search for these orders
remains unverified.
[Issue #45072](https://github.com/the-omega-institute/trureturing/issues/45072)
