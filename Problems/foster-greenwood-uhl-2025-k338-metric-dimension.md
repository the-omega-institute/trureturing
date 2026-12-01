---
slug: foster-greenwood-uhl-2025-k338-metric-dimension
bibkey: fostergreenwooduhl2025middlecone
doi: 10.48550/arXiv.2507.16169
url: https://arxiv.org/html/2507.16169v1#S5.Thmtheorem2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.metric_dimension_eq_sixteen
---

# Metric dimension of the direct product K₃ × K₃ × K₈

## Problem

Example 5.2 gives bounds of 15 and 16 for the metric dimension of the direct
product $K_3\times K_3\times K_8$. Vertices are triples, and adjacency
requires all three coordinates to differ. Determine the minimum cardinality
of a set of landmarks whose shortest-path distances distinguish every
pair of vertices. [Versioned source, §5.1 and Example 5.2](https://arxiv.org/html/2507.16169v1#S5.Thmtheorem2)

## Motivation

This is a specific case of the upper-cone question about which direct
products have metric dimension $2n_3-1$ and which have metric dimension
$2n_3$.

## Gap

The authors give a resolving set of size 16. Exact optimality requires
ruling out every resolving set of size at most 15.

## Route

A common external cross center for two third-coordinate fibers makes
the two vertices above it have identical distances to every landmark.
Pairwise exclusion of such centers forces a hypothetical resolving set
with at most 15 landmarks to have one singleton fiber and seven double
fibers. With the singleton at $o$, each double fiber admits an external
center among $o$ and the four cells differing from it in both coordinates.
Pigeonholing the seven double fibers into these five cells yields a
shared center. The authors' 16 landmarks attain the bound.

## Falsifier

A resolving set of at most 15 landmarks on the stated direct product
would refute the lower bound. A pair with identical distance profiles
to the authors' 16 landmarks would refute their construction.

## Evidence

The Lean theorem equates the natural infimum of attainable finite resolving
set sizes with 16. The proof identifies the coordinate distance formula
with the graph's shortest-path distance and excludes all smaller resolving
sets by the fiber argument.

## Triage

- [proved: D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.metric_dimension_eq_sixteen]
  The exact metric dimension is 16.

## ASSUMED-UNVERIFIED

The source details follow the cached reading of arXiv:2507.16169v1.
The journal version of Example 5.2, the completeness of the later-literature
search, and priority for exact optimality remain unverified.
