---
slug: koprowski-lewis-hyperrook-recognition
bibkey: koprowski2026enumeration
doi: 10.48550/arXiv.2602.22129
url: https://arxiv.org/abs/2602.22129v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Hypermatrix/HyperrookRecognition.result
---

# Intrinsic recognition of Koprowski–Lewis hyperrook placements

## Problem

Koprowski and Lewis ask in §5.3 whether their hyperrook placements admit an intrinsic description from the arrangement, analogous to the occupancy description of ordinary full-rank rook placements. There are two binary faces of size $(k+1)\times k$. In the standard pair, the ones of column $j$ lie in rows $j$ and $j+1$. The same permutations of rows and columns act on both faces in their fixed order. [arXiv v1, §5.3](https://arxiv.org/html/2602.22129v1#S5.SS3) · [Journal edition, §5.3](https://doi.org/10.54550/ECA2027V7S1R3)

## Motivation

The permutation-orbit definition uses a global relabeling. Each arrangement supplies a labeled directed graph directly by drawing the arc from its front occupied row to its back occupied row in each column.

## Gap

The two faces have exactly one occupied cell per column and at most one per row. The paper observes that disjoint supports and distinct empty rows still permit extra arrangements for $k>2$. Its §4.1 parametrizes the orbit using a full cycle. The registered recognition criterion uses the original labeled cells and the rank of one difference matrix. [Preregistration #35380](https://github.com/the-omega-institute/trureturing/issues/35380)

## Route

Occupancy bounds both directed degrees by one. The front face leaves one row without an outgoing arc. In an acyclic graph the rows of this kind correspond to weak components, so the graph has one component. Ordering its rows along the path and using the original column labels recovers the row and column permutations. That reconstructs both faces simultaneously.

The transpose of the face difference sends a row function to its differences across the arcs. Its kernel therefore has one free scalar for each weak component. The difference has rank $k$ exactly when there is one component. A directed cycle would belong to a component distinct from the component of the row with no outgoing arc. The argument uses any field, including characteristic two.

## Falsifier

An occupied binary pair for which acyclicity, a labeled spanning directed path, the simultaneous permutation orbit, or rank $k$ of the signed face difference disagree would contradict the recognition result.

## Evidence

The result is `D5/S3/Combinatorics/Hypermatrix/HyperrookRecognition.result`. It uses the actual binary entries, the product with two permutation matrices, the original column labels and nonempty directed reachability, including loops.

## Triage

Tier 1, theorem, resolution Proved. The result includes the natural empty-column case with one row and rank zero. The published question concerns positive sizes.

## ASSUMED-UNVERIFIED

Priority beyond the literature checked in the preregistration remains unverified.
