---
slug: mizukai-2026-negami-open-comparison
bibkey: mizukai2026negami
doi: 10.48550/arXiv.2609.05936
url: https://arxiv.org/abs/2609.05936v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Polynomials/CyclicRankEstimate.coeff_split
---

# Mizukai’s Negami polynomial and bigraded algebra comparison

## Problem

The unnumbered **Open comparison problem** in §10, printed p. 7, asks “Find two loopless graphs with equal Negami polynomials whose algebras $N(G)$ are nonisomorphic as rank/edge-bigraded algebras, or prove an appropriate determination theorem.” The surrounding text requires an isomorphism-invariant obstruction beyond the Hilbert polynomial and socle dimensions. Section 9 uses an arbitrary field. [Printed question](https://arxiv.org/pdf/2609.05936v2#page=7) · [Issue #44973](https://github.com/the-omega-institute/trureturing/issues/44973)

## Motivation

The frozen rank-state coefficient split in CyclicRankEstimate organizes subsets by their ranks and sizes. Mizukai’s polynomial also records these counts for spanning states. His algebra adds multiplication, which depends on which subsets are disjoint and on whether rank adds on their union.

## Gap

Even equal counts of subsets in all rank and edge degrees leave open whether the multiplication operations define isomorphic algebras. The comparison quantifies over equivalences that can mix basis vectors in each homogeneous piece.

## Route

On vertices 0 through 6 use the common edge set 01, 02, 03, 04, 06, 12, 13, 15, 16, 23, 24, 45. Add 46 to G and 35 to H. Match deletion states by identity and contraction states by an endpoint bijection. Compare the dimensions in bidegree (1,1) of the spans of kernels of multiplication by all nonzero elements in bidegree (2,3). The spans have dimensions 11 and 12 over any field.

## Falsifier

A mismatch in the actual-edge bijections, the spanning component counts, the square-zero quotient multiplication, the rank and edge grading, or the kernel-span transport would invalidate the proposed bridge. The rank-two triple check and the injectivity of the nonzero product coordinates test the dimension computation.

## Evidence

The Lean proof checks polynomial equality on actual edge subsets. It constructs the rank subquotients of the square-zero edge quotient in Definition 9.1 of arXiv v2. Multiplication descends to those classes and gives the subset-basis rule in Lemma 9.2. The proof identifies each edge-count piece with the corresponding piece of the basis algebra and uses the induced product from bidegrees (1,1) and (2,3) into (3,4) to compute the obstruction. The obstruction transports across every rank/edge-bigraded algebra equivalence. [Rank filtration](../D5/S3/Combinatorics/Graph/Polynomials/Mizukai/RankFiltration.lean) · [Lean settlement](../D5/S3/Combinatorics/Graph/Polynomials/Mizukai/OpenComparison.lean) · [Literature note](../Library/GraphMetrics/mizukai2026negami.md)

## Triage

The fixed seven-vertex pair satisfies the counterexample alternative of the comparison problem for every field. The settlement declaration is `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/OpenComparison.mizukai_open_comparison`.

## ASSUMED-UNVERIFIED

The literature screen is bounded to the sources recorded in issue #44973. Publication priority beyond those sources remains unverified. [Issue #44973](https://github.com/the-omega-institute/trureturing/issues/44973)
