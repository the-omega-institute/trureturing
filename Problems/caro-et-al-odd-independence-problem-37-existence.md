---
slug: caro-et-al-odd-independence-problem-37-existence
bibkey: caro2025oddindependencefoundations
doi: 10.48550/arXiv.2509.20763
url: https://arxiv.org/abs/2509.20763v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome.IsOddIndependent
  - D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion54Refutation.legal
---

# An additional example for Caro et al. Problem 37

## Problem

Problem 37 on page 31 concerns connected triangle-free graphs regular of
odd degree $r$. Condition (i) asks that every open neighborhood be a maximum
odd independent set. Conditions (ii) and (iii) ask that some open neighborhood
be a maximum odd independent set and that the odd independence number be
$r$, respectively. The authors name the Petersen graph and $K_{t,t}$ for odd
$t$, then ask, “Are there more?” [Primary source, page 31](https://arxiv.org/pdf/2509.20763v2#page=31)

## Motivation

An odd independent set is independent and gives every outside vertex either
zero or an odd number of selected neighbors. A connected triangle-free cubic
graph with maximum odd independent open neighborhoods satisfies all three
conditions at $r=3$. [Primary source, page 1](https://arxiv.org/pdf/2509.20763v2#page=1)

## Gap

The target is the existence of an additional example. The general
characterizations in (i)–(iii) are separate questions.
[Scoped preregistration](https://github.com/the-omega-institute/trureturing/issues/45852)

## Route

Take GP(7,2) on two copies of the integers modulo seven. The outer and inner
rings use steps one and two, respectively, and spokes join equal indices.
Triangle-freeness and the common-neighbor bound give odd independence of
each open neighborhood. Two selected neighbors force the third, after which
the local adjacency check excludes any further selection. When no two
selected vertices have a common neighbor, their closed neighborhoods are
disjoint four-element sets in a fourteen-element vertex set.

## Falsifier

An outside vertex with exactly two neighbors in an open neighborhood would
violate odd independence. An odd independent set of size at least four would
violate maximality. The proof excludes both configurations.

## Evidence

The Lean theorem `D5/S3/Combinatorics/OddIndependence/CaroProblem37.result`
proves connectedness, triangle-freeness, cubic regularity, odd independence
and size three of each open neighborhood, the upper bound for all odd
independent sets, and nonbipartiteness. Its order certificate excludes the
ten-vertex Petersen graph. Nonbipartiteness excludes all complete bipartite
graphs. [Blueprint](../Blueprint/D5/S3/Combinatorics/OddIndependence/CaroProblem37.md)

## Triage

The existence clause is proved by GP(7,2), which satisfies all three
conditions. The proof splits odd independent sets according to whether a
vertex sees two selected neighbors. In that case the set must be the
vertex's neighborhood. In the other case the packing bound applies.

## ASSUMED-UNVERIFIED

Priority beyond the literature screen in the preregistration and the scoped
follow-up search is unverified.
