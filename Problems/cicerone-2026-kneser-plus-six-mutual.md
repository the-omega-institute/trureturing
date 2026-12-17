---
slug: cicerone-2026-kneser-plus-six-mutual
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders
---

# Mutual Kneser visibility at order k + 6

## Problem

For each natural number $k\ge 60$, put $n=k+6$ and $N=\binom n2$.
The greatest attainable mutual cardinality in $K(n,2)$ is $N-k-5$.
The vertices are two-element ground subsets, adjacent when disjoint.
Every distinct nonadjacent pair of selected vertices needs $k+1$
internally disjoint shortest paths in the original graph with internal
vertices outside the selection.
[Definition 2.1](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

For $k\ge 60$, the order $n=k+6$ satisfies $7\le n\le 2k+5$
and $k+1<\binom{n-3}{2}$. It belongs to the remaining order range
in Problem 1. Theorem 6.8 deals with $n\ge 2k+6$, and the adjacent
frozen boundary results cover orders $k+7$ and $k+8$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8) · [Boundary orders](../Blueprint/D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.md)

## Gap

Two distinct nonadjacent Kneser vertices have a ground triple as
their union. Each triple containing at least two selected pairs
requires $k+1$ omitted pairs disjoint from it. Both the upper bound
and attainment at order $k+6$ follow by controlling these omissions.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1) · [Lemma 6.5](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem5)

## Route

Thin a putative larger selection to exactly $k+4$ omissions.
Every vertex belongs to an active triple, so every omitted degree
is at most three. The degree sum gives at least 31 vertices of
degree two or more, enough to choose three pairwise nonadjacent
vertices of degree at least two. This active triple touches at
least six omissions, while at most three may touch it.

For attainment, omit all $k+5$ edges of the full star. A triple
containing the center has only one selected pair, so every active
triple consists of three leaves. It touches exactly three omitted
edges, one per leaf, leaving exactly $k+2$ disjoint omissions.
This meets the threshold of $k+1$.

## Falsifier

A mutual selection of size $N-k-4$ contradicts the upper bound.
An active triple with fewer than $k+1$ disjoint omissions in the
star complement invalidates the attaining construction.

## Evidence

- `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.mutual_six_exact`

The declaration states `IsGreatest` on attainable cardinalities under
`MutualShortest`.

## Triage

Tier 1. The proof is uniform for all natural $k\ge 60$.
[Issue #45091](https://github.com/the-omega-institute/trureturing/issues/45091)

## ASSUMED-UNVERIFIED

Literature priority outside the bounded search for order $n=k+6$
remains unverified.
[Issue #45091](https://github.com/the-omega-institute/trureturing/issues/45091)
