---
slug: bourneuf-et-al-2026-comparability-clique-queries
bibkey: bourneufetal2026cliqueaggregation
doi: 10.48550/arXiv.2612.27179
url: https://arxiv.org/abs/2612.27179v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Comparability/IntervalInterpolation.recoverLongChain_of_bilinear
---

# Fast clique queries into the comparability-graph aggregator

## Problem

> Does there always exist an algorithm which beats the brute-force approach? We do not know the answer. For example, in our proof of polynomial aggregation for comparability graphs, we rely upon the Poincaré-Miranda theorem in a non-constructive way to assert that some dense member of our aggregator contains a given clique $K$. Thus, to actually produce the dense subgraph containing $K$, we do not know of a method faster than brute force.

This is the comparability-graph case of the clique-query question in Section 1.5. The query must return a containing member of a family fixed before the query. [Published question](https://arxiv.org/html/2612.27179v1#S1.SS5.p8.1) · [Issue #45167](https://github.com/the-omega-institute/trureturing/issues/45167)

## Motivation

The construction in Section 6 allows all short maximal cliques and, above that threshold, unions of fixed padded intervals and singletons. Even the short portion can be large. A complete $s$-partite graph with $m$ vertices in each part has $m^s$ maximal cliques of size $s$. The fixed family includes all of them. [Section 6](https://arxiv.org/html/2612.27179v1#S6)

## Gap

The published analytic proof gives the existence of a padded-interval witness. The question asks for a fast query algorithm that locates a member of the already fixed family. CliqueAgg constructs a different family. The literature priority claim is limited to the paper, that predecessor and the sources reviewed in the issue. [CliqueAgg](https://arxiv.org/html/2512.03960v1#S3) · [Issue #45167](https://github.com/the-omega-institute/trureturing/issues/45167)

## Route

Fix the label-ordered padding policy and set $p=\lceil16/\varepsilon\rceil$ for $0<\varepsilon<1$. Extend the query greedily and return the maximal clique if its size is at most $(2p+3)p$. Otherwise order the maximal clique as a chain. Index the open-interval counts, scan common heights, and recover a path through $p$ layers of rounded cuts. Each transition gives the key for a fixed padded interval. The union of those pieces and the cut endpoints contains the chain. The nonconsecutive pieces are disjoint and pairwise complete, which gives the density bound for every accepted path.

## Falsifier

An invalid blocker, an admissible input without a returned containing member, an accepted path outside the fixed family, or a violation of the array-model resource bounds would defeat the corresponding claim.

## Evidence

The theorem `D5/S3/Combinatorics/Graph/Comparability/CliqueQuery.query_correct` certifies both branches for every input clique on a supplied strict-order table. The companion exposition derives density and the $O(pn^2)$ word-operation and $O(n^2+pn)$ peak-word bounds. For a graph input, fixed transitive orientation and dense table construction are a cited preprocessing application. [McConnell and Spinrad](https://doi.org/10.1016/S0012-365X(98)00319-7)

## Triage

Tier 1 for the discrete query and lookup policy.

## ASSUMED-UNVERIFIED

Global literature priority remains unverified. The analysis uses a word-RAM model with exact integer $p$ supplied to the table query.
