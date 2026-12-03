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

The rank test requires occupancy on both faces. At $k=1$, take $A=e_0$ and $B=0$, where $e_i$ is the column with a single $1$ in row $i$. The difference has rank one over every field, although the back face has an empty column. The row condition matters even when each column of each face has one $1$. At $k=2$, take $A=[e_0,e_0]$ and $B=[e_1,e_2]$. The two difference columns are independent over every field, as rows $1$ and $2$ force their respective coefficients to vanish in any linear relation. The front face uses row $0$ twice, and both arcs leave that row.

Under occupancy, the proof gives the identity
$\operatorname{rank}_F(A-B)+c=k+1$ over any field $F$, where $c$ is the number of weak components of the directed graph on all rows, including isolated rows. Each column makes a vector in the transpose kernel take equal values at the ends of its arc. Each weak component therefore contributes one free scalar, and rank-nullity gives the identity. The rank is exactly $c-1$ below full column rank.

This settles recognition in §5.3. The enumeration of nondegenerate hypermatrices is outside this conclusion. Conjecture 3.1 has a separate counting proof. The component identity describes rank loss for occupied binary faces, and the general lower-rank theory asked for in §5.4 remains open here. [Conjecture 3.1 dossier](koprowski-lewis-2026-conjecture-3-1-hypermatrix-count.md) · [arXiv v1, §5.4](https://arxiv.org/html/2602.22129v1#S5.SS4)

## ASSUMED-UNVERIFIED

Priority beyond the literature checked in the preregistration remains unverified.
