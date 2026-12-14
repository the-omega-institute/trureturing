---
slug: frasser-2026-expanded-flag-graph-automorphisms
bibkey: frasser2026flagexpansion
doi: 10.48550/arXiv.2612.17499
url: https://arxiv.org/abs/2612.17499v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/FiniteGeometry/ProjectivePlaneIntegerLattice
---

# Frasser’s Problem 3 on expanded flag graph automorphisms

## Problem

Carlos E. Frasser asks the following question in *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*, §6.5, p. 21.

> Study the automorphism group of \(G_K(\mathcal D)\) and determine the extent to which the automorphisms of the underlying BIBD extend to automorphisms of the expanded graph.

The question concerns every symmetric $2\!\operatorname{-}(v,k,1)$ design
with $k\ge 3$ and every integer $K\ge 1$. Definition 3.1 gives a clique of
$K$ clones for each point, a clique of flags for each block, and edges from
each flag $(p,B)$ to all clones of $p$. At $K=1$ this is the graph of
Definition 2.2. [Versioned paper](https://arxiv.org/pdf/2612.17499v1#page=21) ·
[DOI](https://doi.org/10.48550/arXiv.2612.17499) ·
[Library note](../Library/FiniteGeometry/frasser2026flagexpansion.md)

## Motivation

The same point-line incidence underlying the projective-plane lattice is
encoded by the edges of the expanded flag graph. Recovering it from adjacency
determines which graph symmetries induce design symmetries.

## Gap

The paper identifies the natural design action and the subgroup of
independent permutations inside point cliques. A full classification needs
to show that those actions exhaust the group and specify how they compose.

## Route

For $K\ge 2$, recover the point fibers as the nonsingleton classes of vertices
with equal closed neighborhoods. For $K=1$, recover the flags as the vertices
in triangles. Among flags, equality or adjacency recovers the block classes.
Edges between point fibers and block classes recover incidence and force the
image of each flag. Within each point fiber the remaining choice is an
arbitrary coordinate permutation.

## Falsifier

In the stated scope, a graph automorphism that mixes point clones and flags,
or one whose induced point and block permutations fail to preserve incidence,
would refute the classification. A pair of lifts violating the stated
coordinate composition rule would refute the multiplication law.

## Evidence

`classification` proves that every graph automorphism is induced by a unique
incidence-preserving pair of point and block permutations and a unique family
of coordinate permutations indexed by the source points. The definition `AutomorphismData.lift`
acts on clones by the point map and coordinate permutation, and on flags by
the point and block maps. `AutomorphismData.lift_comp` gives multiplication.
If the second lift has point map $t$ and coordinate maps $\tau_p$, and the
first has point map $s$ and coordinate maps $\sigma_p$, then their composite
applies the second lift first. The point map is $s\circ t$, the block maps
compose in the same order, and the coordinate map at $p$ is
$\sigma_{t(p)}\circ\tau_p$. [Lean source](../D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.lean) ·
[Preregistration #44316](https://github.com/the-omega-institute/trureturing/issues/44316)

## Triage

Proved. Projection onto the design automorphism group has kernel
$\prod_p \operatorname{Sym}(K)$ and a homomorphic section given by identity
coordinate maps. The group is the corresponding semidirect product, with
the design automorphism group reindexing the factors by its action on points.
The kernel is trivial for $K=1$. The Lean result applies to any incidence
relation with at least three distinct points per block and $K\ge 1$.
Preregistration classifies the question as Tier 1 and records a bounded
literature search with no answer found in the checked sources. [#44316](https://github.com/the-omega-institute/trureturing/issues/44316)

## ASSUMED-UNVERIFIED

Literature completeness and priority beyond the search recorded in #44316
remain unverified.
