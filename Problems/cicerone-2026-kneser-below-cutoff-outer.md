---
slug: cicerone-2026-kneser-below-cutoff-outer
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
---

# The outer Kneser visibility maximum below the order cutoff

## Problem

For all natural numbers $k,n$ with $60\le k$ and
$k+9\le n\le 2k+5$, the greatest attainable size of an outer
set $X$ in the original $K(n,2)$ is $\binom{n}{2}-k-7$.
The vertices of $K(n,2)$ are the two-element ground subsets, with
adjacency given by disjointness. Every distinct nonadjacent pair
with at least one endpoint in $X$
must have $k+1$ internally disjoint shortest paths in this graph
whose internal vertices lie outside $X$.
[Definition 2.2(ii)](https://arxiv.org/html/2612.20000v1#S2) · [Issue #45052](https://github.com/the-omega-institute/trureturing/issues/45052)

## Motivation

This interval is part of the outer branch of Problem 1 in
arXiv:2612.20000v1. With $B=\binom{n-3}{2}$ the interval satisfies
$k+1<B$. Theorem 6.8 starts at $n=2k+6$. The neighboring
high-fault result uses $r=B-(k+1)$ and $2r+3\le n$, whereas this
interval satisfies $n<2r+3$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8) · [Issue #45020](https://github.com/the-omega-institute/trureturing/issues/45020)

## Gap

A distinct nonadjacent pair has union a ground triple. Its usable
middle vertices are the omitted pairs disjoint from that triple.
Definition 2.2(ii) and Lemma 4.1 make a triple active as soon as it
contains a selected pair. The exact value requires ruling out
larger selections and giving a selection that leaves at least $k+1$
disjoint omissions for every active triple.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1) · [Lemma 6.5](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem5)

## Route

For a putative larger selection, take a subfamily with exactly $k+6$
omissions. In the graph of those omitted edges the average-degree
constraint produces a triple spanning at most one omitted edge
and incident to at least six. The triple contains at least two
pairs in the subfamily, so it is active in the original selection
and has at most $k$ disjoint omissions there. For attainment, omit
the $k+7$ consecutive edges of a path on $k+8$ ground points.
Every triple meets at most six path edges by the degree-two bound.

## Falsifier

A larger selection with at least $k+1$ disjoint omissions at every
triple containing at least one selected pair would contradict
the upper bound. A triple meeting more than six edges of the
omitted path would contradict the attainment count.

## Evidence

`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff.outer_below_cutoff_exact`
asserts the greatest attainable cardinality using the original
`OuterShortest` predicate. The path construction gives an
attaining selection, and the outer shortest-path bridge
converts the disjoint omissions to internally disjoint shortest paths.

## Triage

Tier 1. The degree count and the omitted path yield the exact value
throughout the specified interval.
[Issue #45052](https://github.com/the-omega-institute/trureturing/issues/45052)

## ASSUMED-UNVERIFIED

Literature priority beyond the bounded search recorded for the
specified interval remains unverified.
[Issue #45052](https://github.com/the-omega-institute/trureturing/issues/45052)
