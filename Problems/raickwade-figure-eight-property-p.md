---
slug: raickwade-figure-eight-property-p
bibkey: raickwade2026graphoperations
doi: 10.48550/arXiv.2612.24884
url: https://arxiv.org/abs/2612.24884v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/FockSpace/ForbiddenNeighbourDeterminant.det_sparse_front
---

# Raickwade’s figure-eight Problem 4.9

## Problem

“Find necessary and sufficient condition on p, q ∈ ℕ≥3 such that ∞(p, q) has property (P).” Section 4.2, item (ii), and Figure 13 identify one vertex of each of two simple cycles. Definition 1.1 requires an invertible real symmetric matrix with exact off-diagonal support and zero inverse diagonal. [Problem 4.9, printed p. 12](https://arxiv.org/pdf/2612.24884v1#page=12) · [Figure 13, printed p. 11](https://arxiv.org/pdf/2612.24884v1#page=11) · [Definition 1.1, printed p. 2](https://arxiv.org/pdf/2612.24884v1#page=2)

## Motivation

The frozen sparse-front determinant identity gives the determinant recurrence for a tridiagonal path block with arbitrary diagonal entries.

## Gap

The path recurrence does not by itself determine which cycle orders admit a witness for the full glued graph. The central inverse entry imposes a condition jointly on the two cut-path blocks.

## Route

The zero central cofactor makes at least one cut-path block singular. Invertibility forbids two singular blocks. A Schur inverse calculation transfers the zero inverse diagonal to the other path, whose principal minors force even order. Conversely, an even path and a cycle witness glue by a correction at the shared diagonal entry.

## Falsifier

A witness for two even cycles or a failure of gluing when one cycle is odd would falsify the equivalence. The cases (3,3), (3,4), (4,3) and (4,4) exercise the four parity combinations.

## Evidence

The exact real-matrix equivalence holds for every natural $p,q\ge3$. The result is that at least one of the two cycle orders is odd. [Lean theorem](../D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight.lean) · [Literature note](../Library/LinearAlgebra/raickwade2026graphoperations.md)

## Triage

Tier 1, published Problem 4.9 with the exact quantified acceptance criterion recorded in [issue #44833](https://github.com/the-omega-institute/trureturing/issues/44833).

## ASSUMED-UNVERIFIED

Earlier results cover the bipartite obstruction and perfect-matching cases. The reviewed sources yielded no explicit earlier full classification. Priority beyond the inspected texts remains unverified because direct full-text access to some older journal references and parts of the index search was unavailable.
