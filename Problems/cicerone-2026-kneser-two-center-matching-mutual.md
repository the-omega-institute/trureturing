---
slug: cicerone-2026-kneser-two-center-matching-mutual
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual
---

# Exact mutual Kneser visibility on the two-center matching interval

## Problem

For every pair of natural numbers $n,k$ with $n\ge100$ and
$2n-9\le k\le2n-13+\lfloor(n-2)/2\rfloor$, the greatest attainable mutual
visibility cardinality in $K(n,2)$ is $\binom n2-(k+10)$.

The vertices of $K(n,2)$ are two-element ground subsets, adjacent when
disjoint. For each distinct nonadjacent pair of selected vertices, the mutual
condition requires $k+1$ internally vertex-disjoint shortest paths in the
original graph, with all internal vertices outside the selection.
[Definition 2.1](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

Serafino Cicerone's Problem 1 asks for the mutual and outer maxima for
$k\ge1$, $7\le n\le2k+5$, and $k<\binom{n-3}{2}$. The matching interval
satisfies these bounds and begins immediately after the two-center result
at $k=2n-10$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Preceding two-center interval](cicerone-2026-kneser-two-center-mutual.md)

## Gap

Two distinct nonadjacent selected ground pairs have a ground triple as their
union. A triple is active when it spans at most one omitted pair. Its
available internal vertices are the omitted pairs disjoint from the triple.
With $m$ omissions, every active triple may meet at most $m-k-1$ omitted edges.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1) · [Lemma 6.5](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem5)

## Route

For attainment, use an omission graph with two adjacent universal centers
and a matching of $k+13-2n$ edges on the $n-2$ leaves. This matching has between
four and $\lfloor(n-2)/2\rfloor$ edges. An active triple lies on the leaves.
It meets six center-to-leaf edges and at most three matching edges, leaving at
least $k+1$ of the $k+10$ omitted pairs disjoint from it.

For the upper bound, thin a putative larger selection to $k+9$ omissions.
The resulting graph would have at least $2n$ edges and active-triple touch cap
eight. If every vertex lies in an active triple, degrees are at most eight
and the degree sum forces at least thirty-four vertices of degree at least
three and a vertex of degree at least four.
A vertex of degree at least four and two of these vertices outside its closed
neighborhood give an active triple meeting at least nine edges.

If the graph has a universal center, remove it. This leaves $n-1$ vertices,
at least $n+1$ edges, and cap five. The edge count is below $2(n-1)-4$, so
without a second universal center every vertex lies in an active triple.
The degree sum then supplies three pairwise nonadjacent vertices of degree
at least two, contradicting cap five. If the original graph has no universal
center and some vertex lies in no active triple, that vertex and a nonneighbor
must be adjacent to all other vertices. Adding their common edge makes both
universal and preserves the cap on the active leaf triples.

With both centers removed, the residual graph has $q=n-2$ vertices,
between three and $\lfloor q/2\rfloor$ edges, and cap two. The edge bound
puts every vertex in an active triple, so degrees are at most two.
If a vertex has degree two, the degree sum is at most $q$ and forces an
isolated vertex. Take those two vertices and an endpoint of an edge away
from the degree-two vertex. Their active triple meets at least three edges.
If every vertex has degree at most one, choose one endpoint of each of
three different edges. Their triple also violates cap two, including when
the residual graph is a perfect matching.

## Falsifier

A feasible mutual selection of size $\binom n2-(k+9)$ at any stated $(n,k)$
would contradict the upper bound. An active triple meeting more than nine
omitted edges in the attaining construction would contradict its feasibility.
At the upper endpoint the claimed values are $4704$ for $n=100,k=236$ and
$4802$ for $n=101,k=238$.

## Evidence

`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityTwoCenterMatching.mutual_two_center_matching_exact`
proves `IsGreatest` on the cardinalities of selections satisfying
`MutualShortest`. The greatest value belongs to that set, which gives
attainment throughout the inclusive interval.
[Lean source](../D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityTwoCenterMatching.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityTwoCenterMatching.md)

## Triage

Tier 1. This resolves the mutual maximum on the matching interval of
Problem 1. Mutual values outside this interval and outer visibility have
separate classification obligations.
[Preregistered interval](https://github.com/the-omega-institute/trureturing/issues/45238#issuecomment-7820985885)

## ASSUMED-UNVERIFIED

Literature priority beyond the scope of the preregistration remains
unverified. [Issue #45238](https://github.com/the-omega-institute/trureturing/issues/45238)
