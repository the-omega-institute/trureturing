---
slug: coron-ferroni-li-2025-question-8-9-forward
bibkey: coronferronili2025chowpolynomials
doi: null
url: https://arxiv.org/abs/2511.13819v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/WeightedLGV/Signed
---

# Coron–Ferroni–Li Question 8.9, forward implication

## Problem

> Question 8.9 If P is a UMEL-shellable poset, is P∗ a TN-poset? Conversely if P is an EL-shellable TN-poset, is P∗ UMEL-shellable?

The domain is finite bounded graded posets. The label order is an arbitrary linear order.
A TN-poset is lower rank uniform and all square minors of its lower Whitney matrix
are nonnegative. Rows and columns each follow increasing rank. [§8.2, p. 41](https://arxiv.org/pdf/2511.13819v2#page=41)

This dossier anchors the first sentence of Question 8.9. [Converse dossier](coron-ferroni-li-2025-question-8-9-converse.md)

## Motivation

The forward implication gives a combinatorial criterion for the dual TN property. It applies to the UMEL-shellable matroid lattices of Question 8.8.

## Gap

The implication requires control of every increasing-index minor and lower rank uniformity.

## Route

The forward implication holds. Uniform widths and descent counts give weighted transitions on a
grid whose columns are the ranks. At one-based label index i the departure height is i−1.
The landing height is the number of distinct labels strictly below the arriving label at the next
vertex. Thus the next one-based index exceeds the landing height. EL uniqueness identifies the
path sum with the number of target elements. Each path starts at height zero in its source column and ends at the top of its
sink column. Monotone landing heights force a shared vertex for strictly ordered
source columns and oppositely ordered sink columns. The signed weighted Lindström–Gessel–Viennot sum then proves nonnegativity of every
minor. Reversing both axes gives the dual lower Whitney matrix.

## Falsifier

A negative minor of the dual Whitney matrix, or failure of lower rank uniformity for the dual of a UMEL-shellable finite bounded graded poset, would falsify the implication.

## Evidence

The theorem uses actual cover labels, arbitrary linearly ordered label types and normalized natural grading. Its Whitney matrix is integral. Embedding the integers into the reals preserves the minor signs. The proof uses the signed weighted LGV theorem, including empty minors, and reverses both rank axes. [Lean](../D5/S3/Combinatorics/Poset/UMEL/DualWhitneyTotalNonnegativity.lean) · [TN definitions](../Library/EdgeLabeling/brandensaudmaialeite2025totallynonnegative.md)

## Triage

### What the settlement shows

The implication is proved by `CoronFerroniLi.umel_dual_tn`. The path count equals the number of endpoints because of EL uniqueness, and the monotone descent cutoff supplies the intersection needed for each independently selected row and column minor. The same theorem implies the matroid-lattice case in Question 8.8. It covers rank zero, diagonal entries and empty minors.

## ASSUMED-UNVERIFIED

The literature search in [#45974](https://github.com/the-omega-institute/trureturing/issues/45974) inspected the three cited preprints. Worldwide priority and exhaustive citation coverage are unverified.
