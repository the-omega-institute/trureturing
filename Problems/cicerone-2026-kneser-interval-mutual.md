---
slug: cicerone-2026-kneser-interval-mutual
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders
---

# Mutual Kneser visibility on the subcubic interval

## Problem

For natural numbers $k,n$ with $59\le n$, $n\le k+3$,
and $k+10\le\lfloor 3n/2\rfloor$, the greatest attainable mutual
cardinality in $K(n,2)$ is $\binom n2-k-7$. Its vertices are
two-element ground subsets, adjacent when disjoint. Each distinct
nonadjacent pair of selected vertices requires $k+1$ internally
disjoint shortest paths in the original graph with internal vertices
outside the selection.
[Definition 2.1](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

These inequalities give $7\le n\le 2k+5$ and $k+1<\binom{n-3}2$,
placing the interval in Problem 1 below the special mutual case of
equation (23). Theorem 6.8 determines the maxima at $n\ge 2k+6$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Equation (23)](https://arxiv.org/html/2612.20000v1#S6.E23) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8)

## Gap

Two distinct nonadjacent vertices have a ground triple as their union.
Each original shortest path has length two and is specified by its
internal ground pair disjoint from the triple. A triple is active if
it contains at least two selected pairs. Each active triple must have
at least $k+1$ omitted pairs disjoint from it. This restricted instance
requires both an upper bound and a construction attaining the bound.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1) · [Lemma 6.5](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem5)

## Route

By downward closure, thin a putative larger selection to $k+6$
omissions. Regard the omitted pairs as edges of a simple graph on
the ground set. An active triple can meet at most five omitted edges.

In the absence of a universal vertex, every vertex lies in an active
triple. Two nonneighbors supply such a triple. For a vertex with exactly
one nonneighbor, the two endpoints cannot both be adjacent to all
other vertices because their combined incidence would require
$2(n-2)>k+6$ omitted edges. Extend the nonedge using a third vertex
nonadjacent to one endpoint. The resulting degree cap of five and the
degree sum force at least seventeen vertices of degree at least two.
The union of two closed neighborhoods has size at most twelve, so
these vertices contain an independent triple that meets at least
six omitted edges.

A universal vertex leaves $r=k+7-n\ge4$ edges off the star. Since
$2r+3\le n$, at least two leaves are isolated in the residual graph.
A vertex of residual degree at least three and two isolated leaves
give the required triple. At maximum residual degree two, take
a degree-two vertex, an endpoint of a residual edge away from that
vertex, and an isolated leaf. The first two vertices together meet
at least three residual edges, even if they are adjacent. In a residual
matching, take endpoints from three distinct edges. Each of these
triples spans at most one residual edge and meets at least three,
in addition to meeting three star edges.

For attainment, omit a spanning star and a matching of $k+8-n$ edges
on its leaves. The interval guarantees $2(k+8-n)\le n-1$, so the
matching fits. There are $k+7$ omissions. An active triple avoids
the center because a triple containing it spans two star edges.
Each leaf has degree at most two in the omitted graph. An active
triple therefore meets at most six omissions, leaving at least
$k+1$ disjoint from it.

## Falsifier

A mutual selection of size $\binom n2-k-6$ contradicts the upper
bound. The construction fails if an active triple leaves fewer than
$k+1$ omitted edges disjoint from it.

## Evidence

- `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityInterval.mutual_interval_exact`

The declaration states `IsGreatest` on attainable cardinalities under
`MutualShortest`.

## Triage

Tier 1. The result settles the stated interval of Problem 1 for the
mutual predicate. The universal-center case uses the sparsity of the
residual graph, while the other case uses independent triples.
[Issue #45138](https://github.com/the-omega-institute/trureturing/issues/45138)

### What the settlement shows

`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityInterval.mutual_interval_exact`
proves the sharp maximum $\binom n2-k-7$ for $59\le n\le k+3$
and $k+10\le\lfloor3n/2\rfloor$. With $k+6$ omissions, an active
triple meeting at least six omitted edges defeats feasibility. An
independent triple gives the obstruction when there is no universal
vertex, and a triple of leaves meeting at least three residual edges
gives it when there is one. A spanning star and a matching on its
leaves attain the bound. The refined interval drops the former
$k\ge60$ requirement and lowers the minimum order from $61$ to $59$.

For $k\ge60$, separate results settle the adjacent orders $n=k+4$,
$k+5$, and $k+6$ through
`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFour.mutual_four_exact`,
`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFive.mutual_five_exact`, and
`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.mutual_six_exact`.
The orders $n=k+7$ and $k+8$ have the same $k\ge60$ scope in
`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_seven_exact` and
`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_eight_exact`.
Problem 1 still calls for results covering the mutual cases outside
the ranges established by this theorem, the adjacent-order results,
and other special cases. In particular, the interval theorem leaves
orders below $59$ and parameters above the subcubic edge budget to
separate arguments wherever they fall in the published question.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Equation (23)](https://arxiv.org/html/2612.20000v1#S6.E23)

## ASSUMED-UNVERIFIED

Literature priority beyond the scope recorded in the preregistration
remains unverified.
[Issue #45138](https://github.com/the-omega-institute/trureturing/issues/45138)
