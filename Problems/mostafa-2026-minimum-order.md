---
slug: mostafa-2026-minimum-order
bibkey: mostafa2026cyclomatic
doi: 10.48550/arXiv.2612.25511
url: https://arxiv.org/abs/2612.25511v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.minimum_order
  - D5/S3/Combinatorics/Graph/Betweenness/MostafaSmallGraphs.result
---

# Mostafa Problem 4 on minimum order at degree diversity two

## Problem

> For each fixed degree diversity \(k\geq 2\), what is the minimum order \(n^{*}(k)\) (and minimum cyclomatic number \(\nu^{*}(k)\)) of a connected graph attaining \(\gamma=\tau_b=\rho=-1\) simultaneously? In particular, is simultaneous \(\tau_b=\rho=-1\) even realizable when \(k=2\)?

This dossier addresses \(n^{*}(2)\) for finite simple connected graphs with exactly two distinct vertex degrees. Betweenness sums shortest-path fractions over unordered pairs of distinct endpoints outside the scored vertex. The three measures use the source's tie conventions, including ascending midranks for Spearman's rho, and require positive denominators. The cyclomatic minimum and the minima at larger degree diversity are separate questions. [Problem 4](https://arxiv.org/html/2612.25511v1#S6.I1.i4) · [Definitions](https://arxiv.org/html/2612.25511v1#S2)

## Motivation

The exact order answers both the minimization question at degree diversity two and the source's specific realizability question.

## Gap

An attaining graph gives an upper bound. The lower bound requires excluding every connected graph of smaller order, with the source scoring and tie conventions.

## Route

Positive-denominator Kendall tau-b equal to minus one forces strict betweenness reversal across different degrees. The Yoshida prefix catalogues cover orders one through seven up to relabeling and complement. The proof checks both orientations of each catalogue entry by kernel reduction and transports degrees and shortest-walk scores along graph isomorphisms.

For attainment, match a triangle to an independent triple, then join each vertex of that triple to the two endpoints of an edge. The six degree-three vertices have betweenness two, and the two degree-four vertices have betweenness three halves. All twelve cross-class pairs are discordant, and all sixteen other pairs tie in both degree and betweenness. All three denominators are positive, and all three correlations are minus one.

## Falsifier

A connected graph on at most seven vertices with two degree values and simultaneous nondegenerate reversal would falsify the lower bound. Failure of connectivity, degree diversity, or any of the three correlation equalities on the eight-vertex construction would falsify the proposed attainment.

## Evidence

The theorem proves the lower bound over arbitrary finite vertex types and gives an attaining graph on eight vertices. The typed Scribe resolution names `D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.minimum_order`. [Lean theorem](../D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.md) · [Frozen state](../Golden/Frozen/state/D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.lean.json) · [Issue #45242](https://github.com/the-omega-institute/trureturing/issues/45242)

## Triage

Theorem. The attained minimum order is eight at degree diversity two.


## ASSUMED-UNVERIFIED

The §3.9 registration for `MostafaBoundedGeodesics.firstWalkLength_eq` has a validated binding. Four attempted bindings remain unresolved. The producer did not classify the parameter packing for `MostafaBoundedGeodesics.score_eq_betweenness` and `MostafaPerfectReversal.strict_cross_class` (`source.params`), the attainment readout for `MostafaMinimumOrder.minimum_order` (`source.observation_data`), or the coordinate dependency for `MostafaSmallGraphs.exists_nondiscordant` (`source.coordinate_dependency`). These declarations still need validated bindings. [Issue #45242](https://github.com/the-omega-institute/trureturing/issues/45242)
