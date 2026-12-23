---
slug: lopez-miret-pujolas-tuite-2026-problem-4-1
bibkey: lopezmiretpujolastuite2026radialmoore
doi: null
url: https://arxiv.org/abs/2612.26511v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Bound
---

# Problem 4.1 on radial Moore graphs

## Problem

In *Graphs with repeats and outliers*, López, Miret, Pujolàs and Tuite ask, “Are all ±1-radial Moore graphs commutative?” Definition 2.1 requires a radial Moore graph with exactly one vertex at distance greater than its radius from each noncentral vertex. The repeat and outlier maps act on the noncentral vertices at radius two. [Definition 2.1](https://arxiv.org/pdf/2612.26511v1#page=6) · [Problem 4.1](https://arxiv.org/pdf/2612.26511v1#page=18)

### Statement echo for degree four and radius two

| Source clause | Input to the nonexistence theorem |
| --- | --- |
| Finite connected undirected simple graph | A finite vertex type with decidable adjacency, a Mathlib simple graph, and its connectedness |
| Order at the Moore bound | The order is $1+4+4(4-1)=17$ |
| Degree four | Every vertex has degree four |
| Radius two and diameter three | A central root has distance at most two to each vertex. The proof only needs the root bound |
| Exactly one outlier for each noncentral vertex | Any two vertices beyond distance two from a given vertex coincide. For central vertices, there are zero such vertices |

## Motivation

The finite degree-four search uses the Moore bound at equality to label all vertices around a central root. The related radius-ball counting methods are recorded in the motivation module. [Source note](../Library/GraphMetrics/lopezmiretpujolastuite2026radialmoore.md)

## Gap

The commutativity question is open here outside the degree-four, radius-two boundary. The all-degree radius-two study has a separate scope. [#45989](https://github.com/the-omega-institute/trureturing/issues/45989)

## Route

The root has exactly one short walk to each other vertex, yielding four disjoint triples. At each vertex the off-diagonal score, adjacency plus the number of common neighbors, sums to sixteen. Each row is all ones or has exactly one zero and one two. The exceptional margins between leaves and branch heads form disjoint directed cycles. Their five types give complete lists of branch placements, after relabeling the branches and the leaves in each branch.

## Falsifier

A graph in this finite class would have an admitted placement and one compatible mask for each of the six pairs of triples. It would have neither three distinct short walks to a single destination nor two distinct short walks to each of two destinations from the same source vertex.

## Evidence

The proof enumerates the 512 Boolean masks for each block subject to the prescribed margins. Every split preserves all choices by branching on one bit. Every terminal certificate exposes an empty choice or a forbidden short-walk multiplicity using edges common to all remaining choices. [Finite boundary theorem](../D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.lean) · [Finite boundary question](https://github.com/the-omega-institute/trureturing/issues/45978)

## Triage

### What the boundary shows

The theorem is the nonexistence of a connected simple 4-regular graph on 17 vertices with a vertex within distance two of every vertex and at most one vertex beyond distance two from each vertex. In Definition 2.1, a central vertex has eccentricity two and a noncentral vertex has a unique outlier. Hence every graph in the literal degree-four, radius-two class would satisfy the theorem's hypotheses. The class is empty, so Problem 4.1 has no counterexample in those parameters.

## ASSUMED-UNVERIFIED

The behavior of the repeat and outlier maps in the remaining parameter range and completeness of the literature screen remain open in this dossier.
