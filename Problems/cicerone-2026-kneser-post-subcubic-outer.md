---
slug: cicerone-2026-kneser-post-subcubic-outer
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityInterval
---

# Exact outer Kneser visibility on the post-subcubic interval

## Problem

For natural numbers $n,k$ with $n\ge61$, $\lfloor3n/2\rfloor<k+10$
and $k+13\le2n$, let $j=k+10-\lfloor3n/2\rfloor$. The greatest
attainable outer cardinality in $K(n,2)$ is $\binom n2-m$, where

| Condition | Omissions $m$ |
| --- | ---: |
| $j=1$, or $j=2$ and $n$ is odd | $k+11$ |
| Remaining $j\le3$ | $k+12$ |
| $j\ge4$ | $k+13$ |

The vertices of $K(n,2)$ are the two-element ground subsets, adjacent
when disjoint. Each distinct nonadjacent pair with at least one selected
endpoint requires $k+1$ internally disjoint shortest paths in the original
graph whose internal vertices lie outside the selection.
[Definition 2.2(ii)](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

Problem 1 asks for the mutual and outer maxima for $k\ge1$,
$7\le n\le2k+5$ and $k<\binom{n-3}{2}$. The post-subcubic hypotheses
imply these inequalities. The lower fault endpoint is
$\lfloor3n/2\rfloor-9$, one above the preceding subcubic interval.
The upper endpoint $2n-13$ is one below the degree-four interval, which
starts at $2n-12$. Theorem 6.8 addresses $n\ge2k+6$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8) · [Subcubic interval](cicerone-2026-kneser-interval-outer.md) · [Variable-degree intervals](cicerone-2026-kneser-variable-degree-outer.md)

## Gap

The union of two distinct nonadjacent Kneser vertices is a ground triple.
The usable middle vertices are omitted ground pairs disjoint from that
triple. Every triple containing at least one selected pair is active and
must leave at least $k+1$ such pairs. With $m$ omissions, this means an
active triple meets at most $m-k-1$ omitted edges.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1)

## Route

The touch count of a triple is its degree sum minus its internal edge
count in the omission graph. At active-triple touch caps $9,10,11$,
the capacities are respectively $b_0=\lfloor3n/2\rfloor$,
$b_1=\lfloor(3n+5)/2\rfloor$ and $b_2=\lfloor(3n+10)/2\rfloor$.
For a noncomplete graph with total degree at least $3n$, the cap $9+i$
forces maximum degree at most $3+i$. At cap 10 the degree-four vertices
form a clique. At cap 11 a degree-five vertex neighbors every other vertex
above degree three. If there is no degree-five vertex, at most two closed
neighborhoods cover all degree-four vertices. These restrictions bound the
total degree at each cap.

Downward closure lets a putative larger selection be thinned to the last
failed omission count. The first test always fails because $k+10>b_0$.
The test $k+11\le b_1$ succeeds exactly when $j=1$ or $j=2$ at odd
order. The test $k+12\le b_2$ succeeds exactly when $j\le3$. Each
failure forces at least one additional omission.

At caps 10 and 11 use one and two disjoint five-cliques respectively.
On the remaining $q$ vertices take the cycle and the matching joining
$a$ to $a+\lfloor q/2\rfloor$ for $0\le a<\lfloor q/2\rfloor$.
This contributes $\lfloor3q/2\rfloor$ edges. Internal clique edges offset
the higher degrees when a triple meets the same clique more than once.
The square of the $n$-cycle has $2n$ edges and every triple meets at most
12 of them. Trim the applicable graph to exactly $m$ edges and omit those
pairs. The remaining family attains the bound under the shortest-path
criterion.

## Falsifier

A feasible omission graph with one more edge than the capacity at the
relevant cap would contradict the upper bound. An active triple meeting
more than $m-k-1$ omitted edges would defeat the proposed witness.

## Evidence

`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityVariableDegree.outerShortest_postSubcubic_exact`
states `IsGreatest` on the sizes of families satisfying `OuterShortest`.
At $j=2$, order 61 with $k=83$ gives 94 omissions and maximum 1736,
while order 62 with $k=85$ gives 97 omissions and maximum 1794.

## Triage

Tier 1 for this uniform outer interval. The bounded literature search
recorded in the preregistration found adjacent results and no covering
resolution. The paper's equation (23) gives a mutual high-fault endpoint,
and its finite table gives small-order values.
[Issue #45142](https://github.com/the-omega-institute/trureturing/issues/45142)

## ASSUMED-UNVERIFIED

Literature priority beyond the preregistered search and the optimal
minimum order for the stated formula remain unverified.
