---
slug: mostafa-2026-minimum-cycle-rank
bibkey: mostafa2026cyclomatic
doi: 10.48550/arXiv.2612.25511
url: https://arxiv.org/abs/2612.25511v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.minimum_order
---

# Mostafa Problem 4 on minimum cycle rank at degree diversity two

## Problem

> For each fixed degree diversity \(k\geq 2\), what is the minimum order \(n^{*}(k)\) (and minimum cyclomatic number \(\nu^{*}(k)\)) of a connected graph attaining \(\gamma=\tau_b=\rho=-1\) simultaneously? In particular, is simultaneous \(\tau_b=\rho=-1\) even realizable when \(k=2\)?

The target is \(\nu^*(2)=6\). For every finite simple connected unweighted graph with exactly two distinct vertex degrees, positive denominators for all three correlations, and \(\gamma=\tau_b=\rho=-1\), the cycle rank \(\nu(G)=|E(G)|+1-|V(G)|\) is at least six. Equality is attained on eight vertices. The scores are degree and unnormalized geodesic betweenness, summing shortest-path fractions over unordered pairs of distinct endpoints outside the scored vertex. The correlations use the source's tie conventions, including ascending midranks for Spearman's rho. [Problem 4, §6](https://arxiv.org/html/2612.25511v1#S6.I1.i4) · [Definitions, §2](https://arxiv.org/html/2612.25511v1#S2) · [Library note](../Library/GraphMetrics/mostafa2026cyclomatic.md)

## Motivation

The order-eight witness gives an upper bound on the cycle-rank minimum. The separate result on minimum order supplies the bound \(|V(G)|\geq 8\). [Minimum-order dossier](mostafa-2026-minimum-order.md)

## Gap

The cycle-rank lower bound must hold at every finite order. The minimum-order bound alone leaves graphs with more vertices and smaller cycle rank to exclude.

## Route

Perfect Kendall reversal with a positive denominator gives strictly larger betweenness at every lower degree. A leaf has zero betweenness, so nonnegativity rules out degree one. If the smaller degree is two, maximum-degree vertex deletion preserves reachability. This supplies a simple chain through a degree-two vertex between distinct higher-degree vertices and a bypass avoiding the chain interior. The bypass bounds opposite first-edge traffic along each chain edge. Forward traffic is therefore nondecreasing, which conflicts with the strict traffic inequalities forced by the endpoint scores. Thus every degree is at least three. [Maximum-degree deletion](../Blueprint/D5/S3/Combinatorics/Graph/Betweenness/MostafaCutVertex.scribe.cs) · [Bypassed-chain obstruction](../Blueprint/D5/S3/Combinatorics/Graph/Betweenness/MostafaEdgeTraffic.scribe.cs)

Handshaking gives \(2|E(G)|\geq 3|V(G)|\). Cycle rank at most five would give \(|V(G)|\leq 8\). With the minimum-order bound, this forces eight vertices and twelve edges, hence degree three at every vertex, contrary to degree diversity two. The attaining graph matches a triangle to an independent triple, then joins each vertex of that triple to both endpoints of an edge. Its thirteen edges give cycle rank six.

## Falsifier

An eligible graph at any finite order with cycle rank at most five would refute the lower bound. Failure of any eligibility condition or of the rank-six count on the eight-vertex graph would invalidate that witness.

## Evidence

The resolution is `D5/S3/Combinatorics/Graph/Betweenness/MostafaCycleRank.minimum_cycle_rank_all_orders`. Its lower bound quantifies over arbitrary finite vertex types with a linear order and decidable adjacency. Its attainment clause gives a connected simple graph on `Fin 8` satisfying the same reversal predicate and the rank equality. [Lean source](../D5/S3/Combinatorics/Graph/Betweenness/MostafaCycleRank.lean) · [Blueprint source](../Blueprint/D5/S3/Combinatorics/Graph/Betweenness/MostafaCycleRank.scribe.cs) · [Issue #45263](https://github.com/the-omega-institute/trureturing/issues/45263)

## Triage

Theorem. The attained minimum cycle rank is six at degree diversity two.

## ASSUMED-UNVERIFIED

The exact minima \(n^*(k)\) and \(\nu^*(k)\) for \(k\geq 3\) lie outside this result.
