---
slug: cicerone-2026-kneser-interval-outer
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders
---

# Outer Kneser visibility on the subcubic interval

## Problem

For natural numbers $k,n$ with $52\le n$, $n\le k+3$,
and $k+10\le\lfloor3n/2\rfloor$, the greatest attainable outer
cardinality in $K(n,2)$ is $\binom n2-k-10$. Its vertices are
two-element ground subsets, adjacent when disjoint. Each distinct
nonadjacent pair with at least one selected endpoint requires $k+1$
internally disjoint shortest paths in the original graph with
internal vertices outside the selection.
[Definition 2.2(ii)](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

The interval satisfies $7\le n\le2k+5$ and $k+1<\binom{n-3}2$,
so it lies in Problem 1. Theorem 6.8 determines the maxima for
$n\ge2k+6$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8)

## Gap

Two distinct nonadjacent vertices have a ground triple as their union.
Each original shortest path has length two, with an internal ground
pair disjoint from the triple. A triple is active if it contains at
least one selected pair. Each active triple must leave at least
$k+1$ omitted pairs disjoint from it. The upper bound and attainment
are both needed on this interval.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1)

## Route

By downward closure, thin a putative larger selection to $k+9$
omissions. Regard these pairs as edges of a simple graph on the
ground set. An active triple meets at most eight omitted edges.
For any ground vertex, a selected pair avoiding it exists since
$k+9<\binom{n-1}2$. Combining them gives an active triple, so the
omitted degree is at most eight.

The degree sum forces at least ten vertices of degree at least
two. For any vertex, choose one of these outside its closed
neighborhood and a third vertex outside both closed neighborhoods.
The independent triple meets at least the first vertex's degree
plus two omissions, so the degree cap falls to six. The degree sum
now forces at least thirteen vertices of degree at least two.
For any vertex $a$, choose a nonneighbor $b$ of degree at least
two outside its closed neighborhood. Extend $a,b$ to an independent
triple using any common nonneighbor distinct from them. The triple
bound gives $d(a)+d(b)\le8$, so their closed neighborhoods cover at
most ten vertices. A vertex of degree at least two outside both
neighborhoods completes an independent triple and forces $d(a)\le4$.

A degree-four vertex must neighbor every other vertex of degree at
least three. Otherwise, extend their nonedge to an independent
triple using a vertex of degree at least two outside both closed
neighborhoods. This triple would meet at least nine omissions.
If a degree-four vertex exists, its closed neighborhood contains
all vertices of degree at least three. There are at most five, so
the degree sum is at most $2n+10$, while $2(k+9)\ge2n+12$.
With maximum degree at most three, the same lower bound on the
degree sum forces at least twelve vertices of degree three. Two
closed neighborhoods contain at most eight vertices, so there is an
independent triple of degree-three vertices meeting nine omissions.

For attainment, index the ground vertices from $0$ to $n-1$. Take
the cycle and the matching that joins $i$ to $i+\lfloor n/2\rfloor$
for $0\le i<\lfloor n/2\rfloor$. The offset edges form a matching
disjoint from the cycle edges. Their union has maximum degree three
and $n+\lfloor n/2\rfloor=\lfloor3n/2\rfloor$ edges. Omit any $k+10$
of them. Every triple meets at most nine omitted edges, leaving
at least $k+1$ disjoint from it.

## Falsifier

An outer selection of size $\binom n2-k-9$ contradicts the upper
bound. The construction fails if an active triple leaves fewer
than $k+1$ omitted edges disjoint from it.

## Evidence

- `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityInterval.outer_interval_exact`

The declaration states `IsGreatest` on attainable cardinalities under
`OuterShortest`.

## Triage

Tier 1. The result settles the stated interval of Problem 1 for the
outer predicate. The cycle and matching achieve the full edge
budget for a graph of maximum degree three.
[Issue #45138](https://github.com/the-omega-institute/trureturing/issues/45138)

### What the settlement shows

`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityInterval.outer_interval_exact`
proves the sharp maximum $\binom n2-k-10$ for $52\le n\le k+3$
and $k+10\le\lfloor3n/2\rfloor$. With $k+9$ omissions, the
active-triple constraints cap the omitted degree at four. A
degree-four vertex confines all vertices of degree at least three
to its closed neighborhood, so the degree sum is at most $2n+10$,
below $2(k+9)$. If every degree is at most three, the degree sum
forces an independent triple meeting at least nine omitted edges.
A spanning cycle and an edge-disjoint matching of offset
$\lfloor n/2\rfloor$ supply the full subcubic edge budget, so taking
$k+10$ of their edges attains the bound. The refined interval drops
the former $k\ge60$ requirement and lowers the minimum order from
$61$ to $52$.

For $k\ge60$, separate results settle the adjacent orders $n=k+4$,
$k+5$, and $k+6$ through
`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFour.outer_four_exact`,
`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFive.outer_five_exact`, and
`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.outer_six_exact`.
The orders $n=k+7$ and $k+8$ have the same $k\ge60$ scope in
`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_seven_exact` and
`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_eight_exact`.
Within Problem 1, the interval and adjacent-order theorems leave
outer cases with $n<52$, $k+10>\lfloor3n/2\rfloor$, or
$k+9\le n\le2k+5$ to separate results, as well as orders $k+4$
through $k+8$ when $k<60$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1)

## ASSUMED-UNVERIFIED

Literature priority beyond the scope recorded in the preregistration
remains unverified.
[Issue #45138](https://github.com/the-omega-institute/trureturing/issues/45138)
