---
slug: cicerone-2026-kneser-two-center-mutual
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual
---

# Exact mutual Kneser visibility with two-center omissions

## Problem

Let $n,k$ be natural numbers with $n\ge100$ and $2n-13\le k\le2n-10$.
The greatest attainable mutual visibility cardinality in $K(n,2)$ is
$\binom n2-m$ with the following four omission counts.

| Fault count $k$ | Omissions $m$ | Greatest cardinality |
| --- | --- | --- |
| $2n-13$ | $2n-4$ | $\binom n2-(2n-4)$ |
| $2n-12$ | $2n-4$ | $\binom n2-(2n-4)$ |
| $2n-11$ | $2n-4$ | $\binom n2-(2n-4)$ |
| $2n-10$ | $2n-3$ | $\binom n2-(2n-3)$ |

The vertices of $K(n,2)$ are two-element ground subsets, adjacent when
disjoint. A selection satisfies the mutual condition when every pair of
distinct nonadjacent selected vertices has $k+1$ internally disjoint shortest
paths in the original graph, all of whose internal vertices lie outside
the selection. [Definition 2.1](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

Serafino Cicerone's Problem 1 asks for the mutual and outer maxima for
$k\ge1$, $7\le n\le2k+5$, and $k<\binom{n-3}{2}$. The four fault counts
above satisfy these bounds and start immediately after the preceding
post-subcubic mutual interval, which ends at $k=2n-14$.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Post-subcubic mutual interval](cicerone-2026-kneser-post-subcubic-mutual.md)

## Gap

Two distinct nonadjacent selected pairs have a ground triple as their
union. Their shortest paths have one internal vertex, which must be an
omitted pair disjoint from the triple. A triple is active when it spans
at most one omitted pair. With $m$ omissions, each active triple must
meet at most $m-k-1$ omitted edges.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1) · [Lemma 6.5](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem5)

## Route

For attainment, take the omission graph $K_{2,n-2}$, with two centers
and $n-2$ leaves. At $k=2n-10$ also omit the center pair. A triple
containing a center spans at least two omitted edges, so all active
triples are leaf triples. Each meets six omitted edges and leaves at
least $k+1$ disjoint omitted pairs. The complement attains the claimed
cardinality at each fault count.

At the first three fault counts, the mutual condition implies the same
condition at $k=2n-14$ by keeping only the required number of paths.
The preceding mutual theorem gives a lower bound of $2n-4$ on omissions
at that endpoint.

At $k=2n-10$, thin any larger feasible selection until it omits exactly
$2n-4$ pairs. Then every active triple meets at most five omitted edges.
A universal vertex in the omission graph would leave $n-3$ residual
edges with an active-triple cap of two, which the residual bound rules out.
If every vertex belongs to an active triple, all degrees are at most five.
The degree sum then forces more than twelve vertices of degree at least
two. Three of those vertices can be chosen pairwise nonadjacent by avoiding
the closed neighborhoods of the first two. Their triple meets at least six
edges. Otherwise some vertex lies in no active triple. That vertex and any
nonneighbor must both be joined to every other vertex, since a triple
containing the two must span at least two edges. Those edges exhaust the
$2n-4$ omissions, leaving three leaves that meet six edges. Both cases
contradict the cap of five.

## Falsifier

A mutual selection of size $\binom n2-m+1$ at any stated fault count
would contradict the upper bound. An active triple meeting more than
$m-k-1$ omitted edges in a proposed construction would contradict its
feasibility.

## Evidence

`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_two_center_exact`
proves `IsGreatest` for the cardinalities of selections satisfying
`MutualShortest`, with attainment at all four fault counts.
[Lean source](../D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.md)

## Triage

Tier 1. The theorem resolves the mutual maximum at these four fault counts
for each $n\ge100$ within Problem 1. The remaining mutual and outer
ranges have separate classification obligations.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Issue #45224](https://github.com/the-omega-institute/trureturing/issues/45224)

## ASSUMED-UNVERIFIED

Literature priority beyond the scope of the preregistration remains
unverified. [Issue #45224](https://github.com/the-omega-institute/trureturing/issues/45224)
