---
slug: yan-xie-huang-xu-2026-problem-5-1
bibkey: yanxiehuangxu2026median
doi: 10.48550/arXiv.2612.06800
url: https://arxiv.org/abs/2612.06800v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph
  - D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube
  - D5/S3/Combinatorics/Graph/Hypercube
---

# Yan, Xie, Huang and Xu’s Problem 5.1

## Problem

> Is every finite $r$-regular $k$-median graph isomorphic to $Q_r$?

[Problem 5.1](https://arxiv.org/html/2612.06800v1#S5.Thmtheorem1)

The graph is simple and undirected. A vertex $\mu$ is medico if the three
shortest-path intervals for $\mu,x,y$ have a unique common point for every
pair $x,y$. This requires each pair to be connected by a path. For
$1\le k\le |V(G)|$, a $k$-median graph has at least $k$ medico vertices.
Thus proving the conclusion with one medico vertex covers every positive
$k$. The target $Q_r$ is the graph on binary strings of length $r$ whose
edges join strings differing in exactly one coordinate.
[Definitions in §1 and §2](https://arxiv.org/html/2612.06800v1#S2)

## Motivation

Theorem 1.3 of the preprint proves the assertion with induced-$K_{2,3}$
exclusion. The repository also formalizes an isometric cube embedding
under that exclusion, and a separate answer to Problem 5.2 about convex
obstructions without a regularity premise.
[Theorem 1.3](https://arxiv.org/html/2612.06800v1#S1.Thmtheorem3) · [MedicoPartialCube](../D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube.lean) · [Problem 5.2](yan-xie-huang-xu-2026-problem-5-2.md)

## Gap

The forbidden-subgraph argument bounds the number of common neighbors
before identifying distance layers with levels of a Boolean lattice.
Problem 5.1 asks whether regularity and the medico property force the
entire cube even when no common-neighbor bound is given.

## Route

The medico vertex orients edges by consecutive ranks. Regularity balances
upward and downward wedge counts and forces upward square completion.
A predecessor count settles rank two. In higher ranks, a third
predecessor with a coordinate outside the union of two predecessor labels
would give two rooted medians with a vertex in the preceding layer.
The resulting union rule and the fixed successor count give a bijection
with all subsets of the root neighborhood and identify inclusion covers
with edges.
[Combinatorial proof](../Blueprint/D5/S3/Combinatorics/Graph/Distances/YanRegularMedicoHypercube.md)

## Falsifier

A finite connected simple $r$-regular graph with a medico vertex and
no graph isomorphism to $Q_r$ would disprove the assertion.

## Evidence

The Lean theorem `yan_xie_huang_xu_problem_5_1` takes a finite carrier,
connectedness, the common neighborhood cardinality $r$ and a root with
a unique median with each pair. The median uses the existing
shortest-path equalities. Repeated entries already have a unique median
in a connected graph, so this is equivalent to the repository's
`Medico` condition on distinct triples. The conclusion is
`Nonempty (G ≃g hypercube r)`.
[Lean theorem](../D5/S3/Combinatorics/Graph/Distances/YanRegularMedicoHypercube.lean) · [Medico](../D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.lean) · [Hypercube](../D5/S3/Combinatorics/Graph/Hypercube.lean)

## Triage

The result answers the published question affirmatively and includes
$r=0$, where the connected graph is a single vertex. The cube
classification also excludes induced $K_{2,3}$ as a consequence.
Theorem 1.3's graph-isomorphism conclusion now applies to the full
regular class in Problem 5.1.
[Published question](https://arxiv.org/html/2612.06800v1#S5.Thmtheorem1)

## ASSUMED-UNVERIFIED

The bounded literature screen covers the pinned preprint, the earlier
medico paper and the local formalizations. Citation-forward coverage
and priority beyond that screen remain unverified.
[Preregistration #44048](https://github.com/the-omega-institute/trureturing/issues/44048)
