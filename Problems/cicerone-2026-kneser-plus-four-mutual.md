---
slug: cicerone-2026-kneser-plus-four-mutual
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders
---

# Mutual Kneser visibility at order k + 4

## Problem

For each natural number $k\ge 60$, put $n=k+4$ and $N=\binom n2$.
The greatest attainable mutual cardinality in $K(n,2)$ is $N-k-7$.
The vertices are two-element ground subsets, adjacent when disjoint.
Every distinct nonadjacent pair of selected vertices needs $k+1$
internally disjoint shortest paths in the original graph with internal
vertices outside the selection.
[Definition 2.1](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

At $n=k+4$ with $k\ge60$, we have $7\le n\le 2k+5$ and
$k+1<\binom{n-3}{2}=\binom{k+1}{2}$. This slice of Problem 1 is
below the special fault level $k=\binom{n-3}{2}-1$ in (23).
Theorem 6.8 applies at $n\ge 2k+6$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Equation (23)](https://arxiv.org/html/2612.20000v1#S6.E23) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8)

## Gap

Two distinct nonadjacent vertices meet in one ground element and
have a ground triple as their union. Each original shortest path
has length two, with a unique internal ground pair disjoint from
the triple. Distinct choices of that pair give internally disjoint
paths. Call a triple active when it contains at least two selected
pairs. The mutual condition requires at least $k+1$ omitted pairs
disjoint from each active triple. The exact value on this slice
requires both an upper bound and a family that attains it.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1)

## Route

By downward closure, thin a putative larger selection to exactly
$k+6=n+2$ omissions. Regard the omitted pairs as edges of a simple
graph on the ground set. An active triple may touch at most five
omitted edges, where an edge touches a triple if it has an endpoint
in the triple.

A vertex of degree at least six with two nonneighbors forms an
active triple with them and contributes at least six touched
omissions. If it has a unique nonneighbor, its degree is $n-2$,
so there are four omitted edges off its star. The nonneighbor has
degree at most four, since all its incidences lie off that star.
Among the leaves, choose a third vertex distinct from and
nonadjacent to the nonneighbor. The resulting triple is active
and again touches at least six omitted edges.

If the omitted graph has a universal center, its degree is $n-1$,
leaving exactly three distinct simple edges on $n-1$ leaves.
The cover argument requires at least six leaves, which follows from
$n\ge64$. For three pairwise disjoint residual edges, choose one
endpoint of each. Otherwise, choose the shared endpoint of two
edges and an endpoint of the third edge different from the shared
one. The three edges then have at most five distinct endpoints.
Add a leaf outside all those endpoints. In either case the three
chosen leaves meet every residual edge and span at most one.
Their triple is active and touches six omissions, the three
residual edges and the three edges from the chosen leaves to the center.

If every degree is at most five, let $s$ count the vertices of
degree at least two. The degree sum gives $2(n+2)\le n+4s$, so
$s\ge17$. Each closed neighborhood has size at most six, and two
together have size at most twelve. Three pairwise nonadjacent
vertices can therefore be chosen from these $s$ vertices. Their
active triple touches at least six omissions.

For attainment, omit a full star and a four-edge matching on
its leaves. The omitted graph has $(n-1)+4=k+7$ edges. Every
triple through the center contains at least two omitted edges,
so every active triple consists of leaves. Each leaf has degree
at most two. An active triple thus touches at most six omissions
and leaves at least $k+1$ disjoint from it.

## Falsifier

A mutual selection of size $N-k-6$ contradicts the upper bound.
The construction fails if a triple is active in the complement of
the star and matching and fewer than $k+1$ edges of the omitted graph
are disjoint from that triple.

## Evidence

- `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFour.mutual_four_exact`

The declaration states `IsGreatest` on attainable cardinalities under
`MutualShortest`.

## Triage

Tier 1. The result covers order $n=k+4$ for every natural $k\ge60$.
[Issue #45113](https://github.com/the-omega-institute/trureturing/issues/45113)

## ASSUMED-UNVERIFIED

Literature priority outside the bounded search for this slice
remains unverified.
[Issue #45113](https://github.com/the-omega-institute/trureturing/issues/45113)
