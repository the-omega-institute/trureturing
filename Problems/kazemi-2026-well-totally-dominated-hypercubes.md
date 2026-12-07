---
slug: kazemi-2026-well-totally-dominated-hypercubes
bibkey: kazemi2026totaldominator
doi: 10.47443/cm.2025.102
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Hypercube
---

# Kazemi’s Question 6.1

## Problem

“Is there any well-totally-dominated hypercube?” The classification asks for all positive integers $d$ such that every pair of inclusion-minimal total dominating sets in $Q_d$ has equal cardinality. Vertices are Boolean $d$-tuples, and two vertices are adjacent precisely when they differ in one coordinate. A total dominating set contains a neighbor of every vertex. [Published Question 6.1, p. 10](https://doi.org/10.47443/cm.2025.102) · [Planning issue #36789](https://github.com/the-omega-institute/trureturing/issues/36789)

## Motivation

Total domination requires that the selected vertices also have neighbors among the selected vertices. A certificate of inclusion-minimality comes from finding, for each selected vertex, a vertex that depends on it for domination.

## Gap

An existential witness settles the printed question. A classification also needs to identify every positive dimension that fails and establish equal size for all minimal sets in each remaining dimension.

## Route

In dimensions one through three, check total domination and single-vertex deletions over all subsets. In every dimension at least four, use the set with even parity outside the last coordinate and the set whose first three coordinates agree. Each has a private neighbor for each of its members, and the two sets have different sizes.

## Falsifier

For the classification, two inclusion-minimal total dominating sets of unequal sizes in one of dimensions one, two or three would disprove the positive direction. A proof of equality for every such pair in any dimension at least four would disprove the negative direction.

## Evidence

`D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.hypercube_wellTotallyDominated_iff` proves the classification for every positive dimension. [Library note](../Library/Hamming/kazemi2026totaldominator.md)

## Triage

Theorem. The positive dimensions are exactly one, two and three.

## ASSUMED-UNVERIFIED

Publication priority for the full classification remains unverified. A bounded Crossref search surfaced the source paper and related work on well-totally-dominated graphs. Bahadır, Ekim and Gözüpek’s Theorem 3.8 covers the complete bipartite cases, which include the one- and two-dimensional cubes. Their paper does not state the classification of hypercubes. [Well-totally-dominated graphs](https://doi.org/10.26493/1855-3974.2465.571)
