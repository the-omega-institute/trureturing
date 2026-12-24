---
slug: behrend-fischer-2018-near-maximal-edge-four-statistic-asm-ast
bibkey: fischer2018enumeration
doi: 10.48550/arXiv.1804.03630
url: https://arxiv.org/abs/1804.03630v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Latin/NearMaximalASMBoundary.nearBoundary_counts
---

# Four-statistic equality on the near-maximal ASM and AST edge slices

## Problem

Ilse Fischer records Behrend’s conjecture in *Enumeration of alternating sign triangles using a constant term approach*, §8, pp. 20–21.

> Then the joint distributions of TL, TR, µ, inv are the same on the sets of order n ASMs and order n ASTs.

For every natural order \(n\ge 2\), each exact boundary pair \((l,r)=(0,n-2)\) or \((n-2,0)\), and all integers \(m,k\), the number of order-\(n\) alternating sign matrices with \((T_L,T_R,\mu,\operatorname{inv})=(l,r,m,k)\) equals the number of alternating sign triangles with that tuple. The matrix boundaries are maximal zero upper corners and the triangle boundaries are maximal consecutive zero columns at the two ends. The statistic \(\mu\) counts minus-one entries. Inversion sums products of defined cells in strictly increasing rows and weakly decreasing columns. [Source note](../Library/LinearAlgebra/fischer2018enumeration.md) · [Issue #45938](https://github.com/the-omega-institute/trureturing/issues/45938)

## Motivation

Gangl’s Theorem 1.1 and Corollary 1.2 give the joint distribution of the two boundaries. Ayyer–Behrend–Fischer’s Theorem 5.5 gives the unrestricted joint distribution of the number of minus ones and inversion. Fixing both boundaries and both weights asks for the common refinement on the two stated slices. [Gangl, §1](https://arxiv.org/pdf/2612.28892v1#page=4) · [Ayyer–Behrend–Fischer, §5.4](https://arxiv.org/pdf/1611.03823v2#page=28)

## Gap

The induction needs a weighted decomposition by exact margins. It uses the previously established maximal-boundary weighted equivalence in the summand whose margins add to the smaller order minus one. [Maximal-boundary result](https://github.com/the-omega-institute/trureturing/issues/45937)

## Route

At order two, exact zero boundaries on both sides would force two distinct ones in the top row of either carrier. For \(n\ge 3\), exact zero on the deletion side forces the unique top-row one at that extreme. Remove its row and the extreme column of a matrix. For a triangle, retain the interior columns in the lower rows and shift both indices down by one. Insertion restores the extreme one and the discarded zeros. Signed alternation and unit row sums persist, as do the matrix column sums and the triangle's support and topmost-nonzero condition.

The minus-one count stays fixed. The removed one at the left extreme has only the zero tail of its own column available in the inversion sum. The removed one at the right extreme pairs with every cell of each lower row and contributes \(n-1\), since each of those signed rows sums to one. The opposite boundary is now exactly \(n-3\). The remaining boundary on the deletion side is zero or one. Those two cases give a smaller near-maximal fiber and a smaller maximal fiber, both at order \(n-1\) and the same shifted integer weight in the matrix and triangle. Induction and `maximalBoundaryFiberEquiv` identify these two summands. The inverse insertions give an equivalence of the original fibers.

## Falsifier

A disagreement of exact cardinalities at any allowed order, boundary pair and integer weight pair falsifies the assertion. A violation of the source conditions, claimed inversion shift, exact margin split or inverse identities falsifies the corresponding step of the proof.

## Evidence

`NearMaximalASMBoundary.asm_delete_corner` and `NearMaximalASMBoundary.ast_delete_corner` prove preservation of the respective source conditions and minus-one count, with the exact inversion shift. `NearMaximalASMBoundary.nearBoundary_counts` gives equality of `Nat.card` on the inherited finite `ASTFiber` and `ASMFiber` carriers. The proof uses `MaximalASMBoundary.maximalBoundaryFiberEquiv` on the maximal summand.

## Triage

### What the settlement shows

The two exact edge slices admit a four-statistic bijection obtained by inverse insertion and deletion, including empty weight fibers. The result settles the stated all-order restriction of Fischer §8. For the other nonmaximal pairs the unrestricted four-statistic question lies outside this result.

## ASSUMED-UNVERIFIED

Complete forward-citation coverage and worldwide priority are unverified.
