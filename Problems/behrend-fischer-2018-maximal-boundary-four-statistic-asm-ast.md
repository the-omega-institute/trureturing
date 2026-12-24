---
slug: behrend-fischer-2018-maximal-boundary-four-statistic-asm-ast
bibkey: fischer2018enumeration
doi: 10.48550/arXiv.1804.03630
url: https://arxiv.org/abs/1804.03630v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Latin/MaximalASMBoundary.maximalBoundary_counts
---

# Maximal-boundary four-statistic equality for alternating sign matrices and triangles

## Problem

Ilse Fischer, *Enumeration of alternating sign triangles using a constant term approach*, arXiv:1804.03630v1, §8, pp. 20–21, records Behrend’s conjecture:

> Then the joint distributions of TL, TR, µ, inv are the same on the sets of order n ASMs and order n ASTs.

The problem here is the maximal-sum boundary restriction of that statement, as specified in [issue #45937](https://github.com/the-omega-institute/trureturing/issues/45937). For every positive order n, natural numbers l,r with l+r=n−1 and integers m,k, the number of ASTs of order n with exact (TL,TR,µ,inv)=(l,r,m,k) equals the number of ASMs with those same four values.

The boundary sizes are the greatest admissible zero corner sizes for ASMs and greatest numbers of consecutive zero outer columns for ASTs. The statistic µ counts entries −1. The inversion number on either array is the sum of products of entries in strictly increasing rows and weakly decreasing columns, over its defined cells.

## Motivation

The unrestricted joint distribution of the number of minus ones and inversion is Ayyer–Behrend–Fischer Theorem 5.5. Gangl Theorem 1.1 and Corollary 1.2 prove the joint boundary distribution. The maximal-sum boundary admits a direct bijection and allows both distributions to be refined simultaneously.

## Gap

Gangl Lemma 2.1 proves the crop-and-rotate bijection on this slice and states preservation of the number of minus ones. The additional mathematical assertion is preservation of the §5.4 inversion sum by that bijection, hence equality of the exact joint four-statistic fibers. Smaller boundary sums remain outside the asserted scope. The cited sources do not establish complete forward-citation coverage.

## Route

Write an AST as an n by (2n−1) rectangle with zeros outside the triangle. After cropping the l left and r right zero columns, n columns remain. Their sums are zero or one by the topmost condition and signed alternation. The n unit row sums force each remaining column to sum to one. Rotate this square through a half-turn. The complement of the triangular support maps exactly to the two prescribed upper zero corners. In the inverse construction rotate back and pad the margins with zeros.

The first matrix row has a nonzero entry, and the two endpoint columns of the AST window each sum to one. Any enlargement of either margin contradicts these facts when l+r=n−1. Cropping or padding zero cells preserves both statistics. The half-turn permutes cells for µ and sends a pair (p,q) to (rev(q),rev(p)) for inversion. Both order inequalities are restored by the swap, and the product is unchanged. The bijection restricts to every joint weight fiber.

## Falsifier

A counterexample would be n≥1, nonnegative l,r summing to n−1, and integers m,k for which the two exact fiber counts differ. A failure of the stated map to preserve the source conditions, exact margins, either weight or the inverse would invalidate this proof route.

## Evidence

The source module is D5/S3/Combinatorics/Latin/MaximalASMBoundary.lean. Its declaration `isAST_iff_source` checks the topmost condition, `isASM_iff_source` checks the nonempty endpoint formulation and `inTriangle_iff_oneBased` transports the index range. `exactBoundaryEquiv` is Gangl’s bijection with explicit inverse. `inversion_rotate`, `inversion_crop`, `inversion_toASM` and `triangleInversion_eq` prove the additional preservation. `maximalBoundaryFiberEquiv` is the induced equivalence on each fiber. `maximalBoundary_counts` is the cardinality equality, with finite carriers separately established using signed-entry encodings into finite products. Its axiom closure is propext, Classical.choice and Quot.sound.

## Triage

Tier 1 restricted theorem, issue #45937. The content proof constructs and verifies a source-faithful bijection and reindexes the inversion sum. The problem resolution is exactly the maximal-boundary subcase. The full four-statistic conjecture involves all admissible boundary sums.

## ASSUMED-UNVERIFIED

Complete worldwide priority and forward-citation coverage are unverified. The paper-to-Lean identification is a source-fidelity comparison.
