---
slug: coron-ferroni-li-2025-question-8-9-converse
bibkey: coronferronili2025chowpolynomials
doi: null
url: https://arxiv.org/abs/2511.13819v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.result
---

# Coron–Ferroni–Li Question 8.9, converse implication

## Problem

> Question 8.9 If P is a UMEL-shellable poset, is P∗ a TN-poset? Conversely if P is an EL-shellable TN-poset, is P∗ UMEL-shellable?

The domain is finite bounded graded posets. The label order is an arbitrary linear order.
A TN-poset is lower rank uniform and all square minors of its lower Whitney matrix
are nonnegative. Rows and columns each follow increasing rank. [§8.2, p. 41](https://arxiv.org/pdf/2511.13819v2#page=41)

This dossier anchors the second sentence of Question 8.9. [Forward dossier](coron-ferroni-li-2025-question-8-9-forward.md)

## Motivation

The question asks whether EL-shellability and total nonnegativity together force UMEL-shellability of the dual.

## Gap

A dual counterexample must satisfy both original premises and exclude every totally ordered UMEL labeling.

## Route

The converse fails for P equal to the order dual of Al Aithan’s S in Figure 12. The incidence lists at the four coatoms of P are 123, 345, 456 and 678. The concrete EL labeling and the integer Whitney minors certify the premises. The proof of the obstruction on S uses Claim 5.1. The strict order of the bottom labels follows from the two-chain interval comparisons. The two descending labels above the inner atom are distinct by uniqueness of the minimum outgoing edge, since the third outgoing label is weakly above the incoming label. The resulting descent counts of two and one violate monotonicity. [Figure 12 and Claim 5.1](https://arxiv.org/pdf/2609.30323v1#page=11)

## Falsifier

A UMEL labeling of S or a failure of either premise for P would invalidate this counterexample.

## Evidence

The common cover-labeling model uses normalized natural grades and integer Whitney matrices. The finite carrier has 14 elements, with 51 intervals and 70 increasing-index square minors of the four-by-four Whitney matrix, including the empty minor. The closed Lean claim quantifies over small carriers and small linear orders, and the private obstruction is universe-polymorphic in the label type. Finite posets and the finitely many used labels admit finite renumberings preserving all comparisons and equalities. [Lean](../D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.lean) · [TN definitions](../Library/EdgeLabeling/brandensaudmaialeite2025totallynonnegative.md)

## Triage

### What the settlement shows

The converse is refuted by `CoronFerroniLi.DualUMELRefutation.result`. Its witness has lower Whitney rows (1,0,0,0), (1,1,0,0), (1,3,1,0), and (1,8,4,1). The obstruction is a failure of descent monotonicity for every EL labeling of S. Additional hypotheses ruling out that obstruction may lead to restricted converses. The forward implication still holds for every UMEL-shellable finite bounded graded poset.

## ASSUMED-UNVERIFIED

The literature search in [#45974](https://github.com/the-omega-institute/trureturing/issues/45974) inspected the three cited preprints. Worldwide priority, exhaustive citation coverage and a classification of restricted converses are unverified.
