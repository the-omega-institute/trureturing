---
slug: cicerone-2026-kneser-plus-five-mutual
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders
---

# Mutual Kneser visibility at order k + 5

## Problem

For each natural number $k\ge 60$, put $n=k+5$ and $N=\binom n2$.
The greatest attainable mutual cardinality in $K(n,2)$ is $N-k-4$.
The vertices are two-element ground subsets, adjacent when disjoint.
Every distinct nonadjacent pair of selected vertices needs $k+1$
internally disjoint shortest paths in the original graph with internal
vertices outside the selection.
[Definition 2.1](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

For $k\ge 60$, the order $n=k+5$ satisfies $7\le n\le 2k+5$ and
$k+1<\binom{n-3}{2}$. This is a slice of Problem 1 below the special
fault level in (23). Theorem 6.8 applies at $n\ge 2k+6$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Equation (23)](https://arxiv.org/html/2612.20000v1#S6.E23) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8)

## Gap

Two distinct nonadjacent Kneser vertices have a ground triple as
their union. Call a triple active when it contains at least two
selected pairs. Each active triple needs at least $k+1$ omitted
pairs disjoint from it. Cicerone's Proposition 6.7(i) supplies
the attaining family. The result on this slice adds the matching
upper bound.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1) · [Lemma 6.5](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem5) · [Proposition 6.7(i)](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem7)

## Route

By downward closure, thin a putative larger selection to exactly
$k+3=n-2$ omissions. In the graph of omitted pairs an active triple
can touch at most two edges. Every ground vertex lies in an active
triple. If a vertex lies on two selected pairs, their union is
such a triple. If it lies on just one, all $n-2$ omitted pairs
contain that vertex, and the one selected pair can be combined
with a selected pair through its other endpoint to form an
active triple. Every vertex therefore has omitted degree at most
two. The degree sum $2(n-2)$ forces at least $n-4$ vertices of
degree two. Choose three pairwise nonadjacent vertices of degree
two by successively avoiding the closed neighborhoods of the
vertices already chosen. Their active triple touches six
omissions, a contradiction.

For attainment, apply Proposition 6.7(i) with clique size $m=n-1$.
Its binomial difference is
$\binom{n-3}{2}-\binom{m-3}{2}=n-4=k+1$, and its lower bound is
$\binom{m}{2}=N-k-4$. The attaining family consists of all pairs
of leaves of a full omitted star. The star has $k+4$ edges.
A triple containing its center contains only one selected pair,
so an active triple consists of three leaves. It touches three
omissions and leaves exactly $k+1$ disjoint from it.
[Proposition 6.7(i)](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem7)

## Falsifier

A mutual selection of size $N-k-3$ contradicts the upper bound.
An active triple with fewer than $k+1$ disjoint omissions in the
star complement invalidates the attaining construction.

## Evidence

- `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFive.mutual_five_exact`

The declaration states `IsGreatest` on attainable cardinalities under
`MutualShortest`.

## Triage

Tier 1. The result covers order $n=k+5$ for every natural $k\ge 60$.
[Issue #45111](https://github.com/the-omega-institute/trureturing/issues/45111)

## ASSUMED-UNVERIFIED

Literature priority outside the bounded search for this slice
remains unverified.
[Issue #45111](https://github.com/the-omega-institute/trureturing/issues/45111)
