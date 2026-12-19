---
slug: cicerone-2026-kneser-plus-six-outer
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders
---

# Outer Kneser visibility at order k + 6

## Problem

For each natural number $k\ge 60$, put $n=k+6$ and $N=\binom n2$.
The greatest attainable outer cardinality in $K(n,2)$ is $N-k-8$.
The vertices are two-element ground subsets, adjacent when disjoint.
Every distinct nonadjacent pair with at least one selected endpoint
needs $k+1$ internally disjoint shortest paths in the original graph
with internal vertices outside the selection.
[Definition 2.2(ii)](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

For $k\ge 60$, the order $n=k+6$ satisfies $7\le n\le 2k+5$
and $k+1<\binom{n-3}{2}$. It belongs to the remaining order range
in Problem 1. Theorem 6.8 deals with $n\ge 2k+6$, and the adjacent
frozen boundary results cover orders $k+7$ and $k+8$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8) · [Boundary orders](../Blueprint/D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.md)

## Gap

Two distinct nonadjacent Kneser vertices have a ground triple as
their union. Each triple containing at least one selected pair
requires $k+1$ omitted pairs disjoint from it. Both the upper bound
and attainment at order $k+6$ follow by controlling these omissions.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1)

## Route

Thin a putative larger selection to exactly $k+7$ omissions.
Each vertex lies in an active triple because some pair of other
vertices is selected. An active triple touches at most six omitted
edges, so all degrees are at most six. The degree sum $2(k+7)$
requires at least fourteen vertices of degree at least two and
a vertex of maximum degree at least three. If the maximum degree
is at least four, choose two vertices of degree at least two
outside the closed neighborhood of the maximum-degree vertex.
The triple has at most one internal omission and touches at
least seven omitted edges. If the maximum degree is three, the
two outside vertices can also be chosen nonadjacent, again
giving an active triple that touches at least seven omissions.

For attainment, omit a disjoint four-vertex clique and a cycle
on the remaining $n-4$ vertices. An active triple contains at
most two clique vertices. Two such vertices share an omitted
edge, keeping the number of touched omissions at most seven.
There are $k+8$ omissions, so at least $k+1$ avoid the triple.

## Falsifier

An outer selection of size $N-k-7$ contradicts the upper bound.
An active triple with fewer than $k+1$ disjoint omissions in the
clique-and-cycle complement invalidates the attaining construction.

## Evidence

- `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.outer_six_exact`

The declaration states `IsGreatest` on attainable cardinalities under
`OuterShortest`.

## Triage

Tier 1. The proof is uniform for all natural $k\ge 60$.
[Issue #45091](https://github.com/the-omega-institute/trureturing/issues/45091)

## ASSUMED-UNVERIFIED

Literature priority outside the bounded search for order $n=k+6$
remains unverified.
[Issue #45091](https://github.com/the-omega-institute/trureturing/issues/45091)
