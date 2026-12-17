---
slug: cicerone-2026-kneser-plus-four-outer
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders
---

# Outer Kneser visibility at order k + 4

## Problem

For each natural number $k\ge60$, put $n=k+4$ and $N=\binom n2$.
The greatest attainable outer cardinality in $K(n,2)$ is $N-k-10$.
The vertices are two-element ground subsets, adjacent when disjoint.
Every distinct nonadjacent pair with at least one selected endpoint
needs $k+1$ internally disjoint shortest paths in the original graph
with internal vertices outside the selection.
[Definition 2.2(ii)](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

At $n=k+4$ with $k\ge60$, we have $7\le n\le 2k+5$ and
$k+1<\binom{n-3}{2}=\binom{k+1}{2}$. This is a slice of the remaining
range of Problem 1. Theorem 6.8 applies at $n\ge 2k+6$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8)

## Gap

Two distinct nonadjacent vertices have a ground triple as their union.
Their original shortest paths have length two and different internal
ground pairs disjoint from the triple. Call a triple active if it
contains at least one selected pair. Each active triple must have
at least $k+1$ omitted pairs disjoint from it. The exact value on this
slice requires an upper bound and an attaining family.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1)

## Route

By downward closure, thin a putative larger selection to exactly
$k+9=n+5$ omissions. Regard the omitted pairs as edges of a simple
graph on the ground set. An active triple can touch at most eight
omitted edges. For a triple of distinct vertices, its touched-edge
count is its degree sum minus the number of omitted edges internal
to the triple.

For every vertex $v$ there is a selected pair among the other vertices
because $\binom{n-1}{2}>n+5$ at $n\ge64$. This pair forms an active
triple with $v$, giving $d(v)\le8$. Let $s$ count vertices of omitted
degree at least two. The degree sum gives $2(n+5)\le n+7s$, so $s\ge11$.
For any $v$, choose a degree-at-least-two vertex outside its closed
neighborhood, which has size at most nine. Choose a third vertex
outside both closed neighborhoods, whose union has size at most
eighteen. The independent triple touches at least $d(v)+2$ omissions,
so $d(v)\le6$.

The degree sum now gives $2(n+5)\le n+5s$, so $s\ge15$. With maximum
degree six, a closed neighborhood has size at most seven and the
union of two has size at most fourteen. The two additional vertices
can both have degree at least two. The independent triple touches at
least $d(v)+4$ omissions, giving $d(v)\le4$.

This last cap gives $2(n+5)\le n+3s$, so $s\ge25$. If a vertex of degree
four has a nonneighbor of degree at least three, choose a third vertex
of degree at least two outside their two closed neighborhoods. The
result is an independent triple touching at least nine omissions.
Thus every degree-four vertex neighbors every other vertex of degree
at least three. If a degree-four vertex exists, and $a$ counts the
vertices of degree at least three, its closed neighborhood gives
$a\le5$, while $2(n+5)\le2n+2a$ gives $a\ge5$. Equality forces all five
to have degree four, so they form a clique. Take two of them and a
degree-at-least-two vertex outside both their closed neighborhoods,
whose union has size at most ten. The triple is active, with one
internal omitted edge, and touches at least $4+4+2-1=9$ omissions.

If instead all degrees are at most three, $2(n+5)\le 2n+a$ forces
at least ten vertices of degree three. The union of two closed
neighborhoods has size at most eight, so these vertices contain
an independent triple. It touches nine omissions.

For attainment, omit three disjoint copies of $K_4$ and a cycle on
the remaining $n-12$ vertices. The omitted graph has
$18+(n-12)=k+10$ edges and maximum degree three. Every triple touches
at most nine omissions and consequently has at least $k+1$ disjoint
omissions.

## Falsifier

An outer selection of size $N-k-9$ contradicts the upper bound.
The construction fails if a triple is active in the complement of
the three cliques and cycle and fewer than $k+1$ edges of the omitted
graph are disjoint from that triple.

## Evidence

- `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFour.outer_four_exact`

The declaration states `IsGreatest` on attainable cardinalities under
`OuterShortest`.

## Triage

Tier 1. The result covers order $n=k+4$ for every natural $k\ge60$.
[Issue #45113](https://github.com/the-omega-institute/trureturing/issues/45113)

## ASSUMED-UNVERIFIED

Literature priority outside the bounded search for this slice
remains unverified.
[Issue #45113](https://github.com/the-omega-institute/trureturing/issues/45113)
