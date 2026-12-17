---
slug: cicerone-2026-kneser-high-fault-outer
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/Transport
---

# The outer maximum in Cicerone's high-fault Kneser range

## Problem

For every pair of natural numbers $n,r$ with $7\le n$ and
$2r+3\le n$, put $B=\binom{n-3}{2}$ and $k=B-1-r$. The selected
proposition gives $\mathrm{f}\mu_o^{(k)}(K(n,2))$ as $10$ for
$(n,r)=(9,3)$ and $(10,3)$, and $\max(n-1,2r+3)$ everywhere else in
that range. The outer number is the maximum size of a set $X$
such that every distinct nonadjacent pair with at least one endpoint in
$X$ has $k+1$ internally disjoint shortest paths in the original
Kneser graph whose internal vertices lie outside $X$.
[Definition 2.2(ii)](https://arxiv.org/html/2612.20000v1#S2) · [Issue #45020](https://github.com/the-omega-institute/trureturing/issues/45020)

## Motivation

Problem 1 asks for both the mutual and outer numbers when $k\ge 1$,
$7\le n\le 2k+5$ and $k<B$, and cites (23) for the mutual value
when $k=B-1$. The selected outer branch always lies in this range.
The part of the published outer range with $n<2r+3$ is outside this
proposition. The paper treats $n\ge 2k+6$ in Theorem 6.8.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8)

## Gap

Lemma 4.1 gives the co-degree criterion for outer visibility, and
Lemma 6.5 identifies the relevant triples for mutual visibility. Scott
and Wilmer's sharp bounds for $s>13$ are $2s+2$ when each edge has
between $1$ and $s$ disjoint companions, and $2s+3$ for non-star
graphs with at most $s$ disjoint companions per edge. Liu, Wang and
Yao give the $2s+3$ pair-family bound for $s\ge 7$ when there are
disjoint members. Their small-$s$ examples include the five-clique at
$s=3$. The visibility calculation derives a disjointness bound from
triples at both boundary orders and identifies the orders at which
the five-clique increases the maximum.
[Cicerone](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem5) · [Scott–Wilmer Theorem 4.1](https://arxiv.org/html/1306.4236#S4.Thmtheorem1) · [Scott–Wilmer Theorem 4.2](https://arxiv.org/html/1306.4236#S4.Thmtheorem2) · [Liu–Wang–Yao](https://arxiv.org/html/2410.20185v4#S1.Thmthm3)

## Route

A distinct nonadjacent pair of Kneser vertices has union a triple $T$.
Its $B$ possible middle vertices are the pairs in the complement of
$T$. Distinct middle vertices give internally disjoint shortest paths.
Therefore an outer set leaves at most $r$ selected pairs outside each
triple containing a selected pair.

Fix a selected pair $e$ and write $D(e)$ for the number of selected
pairs disjoint from it. Each point outside $e$ meets at least
$D(e)-r$ of those pairs. The degree sum bounds $D(e)$ by $r$
in the interior and by $r+1$ at the two boundary orders. In families
of size at least $2r+4$, an additional active triple rules out the
boundary degree patterns attaining $r+1$. Counting pairs against
two disjoint selected pairs gives the bound $2r+4$. Equality at the
boundary forces the five-clique and $r=3$. An intersecting family has
at most $n-1$ pairs.

## Falsifier

A selected family above the displayed value satisfying all the active
triple inequalities would contradict the upper bound. A discrepancy in
the count of usable middle vertices would invalidate the use of those
inequalities as a criterion for the original-graph maximum.

## Evidence

`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityOuter.outer_source_exact`
gives a greatest attainable cardinality under the original-graph
shortest-path predicate. A full star attains $n-1$, the join of one
edge and $r+1$ independent points attains $2r+3$, and the complete
graph on five points, with unused ground points isolated, attains 10
at the two exceptional orders.

## Triage

Tier 1. The residual degree bound for large families, the boundary
cases and the equality analysis yield an exact outer maximum.
[Issue #45020](https://github.com/the-omega-institute/trureturing/issues/45020)

## ASSUMED-UNVERIFIED

Priority beyond the preregistration's bounded literature search remains
unverified. Direct Zenodo search was unavailable in that screen.
[Issue #45020](https://github.com/the-omega-institute/trureturing/issues/45020)
