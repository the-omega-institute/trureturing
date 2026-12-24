---
slug: agarwal-et-al-2026-bipartite-ladder-cuts
bibkey: agarwalbasakdubeyghosh2026laddercuts
doi: 10.48550/arXiv.2612.16996
url: https://arxiv.org/abs/2612.16996v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/FiniteRelativeSimplicialCollapse.collapseEquiv
---

# Bipartite ladder cut complexes at codimension three

## Problem

Question 9.2 asks “What are the homotopy types of Δ₂ₙ₋₄ and Δ₂ₙ₋₃ for
the bipartite ladders?” The Δ₂ₙ₋₃ branch ranges over every circular ladder
with even n ≥ 5 and every Möbius ladder with odd n ≥ 5. [Question 9.2](https://arxiv.org/html/2612.16996v1#S9.Thmtheorem2)

## Motivation

Tier 1. The paper identifies the neighborhood complex and gives Betti
numbers for small examples. The branch asks for a homotopy equivalence at
all allowed sizes. `collapseEquiv` gives a homotopy equivalence of
realizations from a sequence of elementary simplicial collapses.
[Section 9.2](https://arxiv.org/html/2612.16996v1#S9.SS2) · [Issue #43565](https://github.com/the-omega-institute/trureturing/issues/43565)

## Gap

The paper settles smaller cut indices and identifies the facets at this
index. The related cut-complex, grid and repository searches recorded
in the issue found no exact theorem for this branch. [Issue #43565](https://github.com/the-omega-institute/trureturing/issues/43565)

## Route

Express rail rows in bipartition colors. A disconnecting triple is exactly the
full neighborhood of an isolated survivor. Each neighborhood triangle has a
free edge joining the rail neighbors. The collapses remove these pairs, so the
retained labeled edges advance a column and preserve color. In each color the
cyclic successor makes one orbit of length n. Its interval realization gives
one circle.

## Falsifier

A disconnecting triple other than a complete neighborhood, a second strict
coface for a rail-neighbor edge, or an additional orbit would falsify a step
of the stated route.

## Evidence

Lean checks the literal cut-complex equality, the elementary collapse
sequence with the original vertex labels, the cyclic interval homeomorphism,
and their composition on the geometric realization in physical rail-row
coordinates. The theorem assumes n ≥ 5 and the seam parity.

`BipartiteLadder` proves the equality with the neighborhood complex used
to start `collapseToCycles`. Its adjacency and neighbor lemmas also
support the free-edge proof and the physical-row and realization bridges.
`BipartiteLadderRows` supplies the physical graph isomorphism used by
`result` and preservation of cut-face membership used by the coordinate
homeomorphism. `BipartiteLadderCollapse` gives the labeled free-pair
sequence consumed by `result` and the successor edges consumed by
`cyclesHomeomorph`. Each retained color class realizes a circle by gluing
consecutive interval endpoints at their shared vertex.

The §3.9 audit is unfinished. Lean proves that the witness-valued readout
is constant as the target point varies with the source parameters fixed.
The main theorem needs a lawful source selection and an enrolled
observation of a map or homotopy in the existential witness, with
point dependence and a bridge to the entire quantified statement.
The linked issue identifies the missing evidence for the supporting
theorems as well. [Escape audit #43580](https://github.com/the-omega-institute/trureturing/issues/43580)

## Triage

Proved in Lean. The bipartite Δ₂ₙ₋₃ realization is homotopy equivalent to
the disjoint sum of two unit circles. The Δ₂ₙ₋₄ branches are outside this
settlement.

## ASSUMED-UNVERIFIED

The literature scope is limited to the source version and the search recorded
in the preregistration. [Issue #43565](https://github.com/the-omega-institute/trureturing/issues/43565)
