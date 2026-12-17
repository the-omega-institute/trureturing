---
slug: cicerone-2026-kneser-post-subcubic-mutual
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityInterval
---

# Mutual Kneser visibility above the subcubic interval

## Problem

Let $n,k$ be natural numbers with $n\ge100$ and
$\lfloor3n/2\rfloor<k+10\le2n-4$. The greatest mutual visibility
cardinality in $K(n,2)$ is $\binom n2-m$, where $m$ is given by the first
applicable row below.

| Condition | $m$ |
| --- | --- |
| $k+7\le\lfloor(3n-3)/2\rfloor$ | $k+7$ |
| $k+8\le\lfloor3n/2\rfloor$ | $k+8$ |
| $k+9\le\lfloor(3n+3)/2\rfloor$ | $k+9$ |
| All three inequalities fail | $k+10$ |

The vertices of $K(n,2)$ are ground pairs, adjacent when disjoint.
Each distinct nonadjacent pair of selected vertices requires $k+1$
internally disjoint shortest paths in the original graph, with all
internal vertices outside the selection.
[Definition 2.1](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

Serafino Cicerone's Problem 1 asks for the mutual and outer maxima for
$k\ge1$, $7\le n\le2k+5$, and $k<\binom{n-3}2$. The interval above
satisfies those inequalities and starts at the first integer value of
$k$ above the subcubic interval for each $n\ge100$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Subcubic interval](cicerone-2026-kneser-interval-mutual.md)

## Gap

Two distinct nonadjacent Kneser vertices have a ground triple as their
union. Their possible internal vertices are exactly the ground pairs
disjoint from that triple. A triple is active when it contains at least
two selected pairs, so it spans at most one omitted pair. With $s$
omissions, each active triple may meet at most $s-k-1$ omitted edges
because it must leave at least $k+1$ disjoint from it.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1) · [Lemma 6.5](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem5)

## Route

Thin a putative larger selection to exactly $m-1$ omissions. If the
omission graph has no universal vertex, every ground vertex lies in
an active triple and has degree at most eight. The degree sum forces
at least sixteen vertices of degree at least three. Two of these
outside the closed neighborhood of a vertex of degree at least four
give an active triple meeting at least nine edges. If every degree
is at most three, an independent triple of degree-three vertices also
meets nine edges. These triples violate the touch cap.

Delete the universal center. Every active triple consists of leaves,
and its three star edges reduce the residual touch cap by three. The
residual graph has positive edge count, and every leaf pair extends
to an active triple with a positive-degree leaf nonadjacent to both.
A residual cap of two forces all degrees to be zero. Caps three,
four, and five bound the residual degree sum by $n-1$, $n+2$, and
$n+5$, respectively. Restoring the star gives the three capacities in
the formula. The failed capacity tests rule out $m-1$ omissions in
the corresponding branches.

For attainment, use a full star and place zero, one, or two disjoint
triangles with a matching on the remaining leaves in the first three
branches. Use a cycle on the leaves in the fourth. Trim residual
edges to reach $m$ omissions. Trimming preserves the bound on edges
meeting any leaf triple, and any triple through the center spans at
least two omitted edges. The complement is a mutual selection of the
stated size.

## Falsifier

A mutual selection of size $\binom n2-m+1$ in the stated range would
contradict the upper bound. An active triple meeting more than
$m-k-1$ omitted edges in a proposed witness would defeat attainment
by that witness.

## Evidence

`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_post_subcubic_exact`
proves `IsGreatest` on attainable cardinalities under `MutualShortest`,
including attainment in each of the four branches.
[Lean source](../D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.md)

## Triage

Tier 1. The theorem resolves this interval of the mutual branch of
Problem 1. The general classification still requires the mutual
values outside this interval that are uncovered by separate results,
and the outer values in the ranges still open for that predicate.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Issue #45215](https://github.com/the-omega-institute/trureturing/issues/45215)

## ASSUMED-UNVERIFIED

Literature priority beyond the scope of the preregistration remains
unverified. [Issue #45215](https://github.com/the-omega-institute/trureturing/issues/45215)
