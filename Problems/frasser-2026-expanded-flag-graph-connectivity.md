---
slug: frasser-2026-expanded-flag-graph-connectivity
bibkey: frasser2026flagexpansion
doi: 10.48550/arXiv.2612.17499
url: https://arxiv.org/abs/2612.17499v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms
---

# Frasser’s Problem 4 on expanded flag graph connectivity

## Problem

Carlos E. Frasser asks the following in *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*, §6.5, p. 21.

> Investigate vertex-connectivity, edge-connectivity, girth, and other structural properties of the constructed families.

The formal result addresses the three specified invariants. For every finite
symmetric $2\!\operatorname{-}(v,k,1)$ design with $k\geq 3$ and every $K\geq 1$,
the graph $G_K$ of Definition 3.1 satisfies
$\kappa(G_K)=k$, $\lambda(G_K)=\min(k+K-1,k(k-1))$, and
$\operatorname{girth}(G_K)=3$.
[Versioned paper](https://arxiv.org/pdf/2612.17499v1#page=21) ·
[Library note](../Library/GraphMetrics/frasser2026flagexpansion.md)

## Motivation

Connectivity measures how many vertex or edge removals the expansion can
withstand. The expansion retains the block cliques and changes the size of
each point clique independently of the design.

## Gap

Problem 4 asks for the three invariants independently of the metric
classification in the paper.

## Route

Pair point pencils at their common block for the vertex bound. For the
edge bound, count crossing edges through split cliques and through the
unique joining blocks of cross-side point pairs.

## Falsifier

A smaller disconnecting cut, a graph without a triangle, or a design in the
stated range whose minimum cut exceeds the proposed value would refute the
corresponding formula.

## Evidence

The Lean theorem `symmetricDesign_connectivity` uses the existing expanded
flag graph. It derives each point's degree in the incidence graph and the
block intersection property from the design hypotheses. The vertex bound
uses disjoint routes between point cliques. The edge bound is attained by
the boundary of a single clone or the boundary of a point clique together
with its flags. Three flags from one block give the girth.
[Lean source](../D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.lean) ·
[Preregistration #44347](https://github.com/the-omega-institute/trureturing/issues/44347)

## Triage

The three named invariants have general Lean proofs in the stated design
range. At K equal to one both connectivities are k. The edge connectivity
reaches k(k−1) at K equal to (k−1)².

## ASSUMED-UNVERIFIED

Literature coverage beyond the search recorded in #44347 remains unverified.
