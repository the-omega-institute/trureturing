---
slug: mitrovic-2025-conjecture-5-1
bibkey: mitrovic2025linearfunctionposet
doi: 10.48550/arXiv.2504.20975
url: https://arxiv.org/abs/2504.20975v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification
---

# Mitrović’s Conjecture 5.1 on reversing listings

## Problem

Let $P$ be a finite poset and let $\omega$ be a bijective listing of its elements. A set of internal borders is compatible when each consecutive block of the listing is a linear extension of the induced subposet. A listing is reversing when every internal border belongs to an inclusion-minimal compatible set. Conjecture 5.1 asserts that for every reversing listing the sum of $(-1)^{n-1-|T|}$ over compatible sets $T$ is nonzero. [Section 3.1 and Conjecture 5.1](https://arxiv.org/abs/2504.20975v1)

## Motivation

The Euler character of the compatible family is a signed count of consecutive decompositions. As in the study of inversions between linear extensions, which order comparisons a listing reverses determines whether it respects the poset order. Here borders allow reversed comparisons to occur across blocks while preserving the order within each block. [Linear extensions and inversions](../D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.lean)

## Gap

Section 5 describes a complete family with vanishing Euler character that cannot arise from a compatible listing. The conjecture concerns those families that do arise from posets. A refutation therefore requires both a realized family and verified vanishing. [Example 3.4 and §5](https://arxiv.org/pdf/2504.20975v1#page=23)

## Route

Transport the partial order to the listing positions. Two positions are in the same consecutive block exactly when no chosen border separates them. Consequently each reversed pair imposes a cut-hitting constraint. For the increasing listing of the chains $5 <_P 3 <_P 1$ and $4 <_P 2$, the essential intervals are $\{1,2\}$, $\{2,3\}$, and $\{3,4\}$.

## Falsifier

A compatible family must have both full coverage by its inclusion-minimal members and Euler character zero. The minimal sets $\{1,3\}$, $\{2,3\}$, and $\{2,4\}$ cover the four internal borders. Adding all four triples and the full set gives the whole family, with Euler character $3-4+1=0$.

## Evidence

The Lean module proves the equivalence between compatibility on induced consecutive blocks and hitting the intervals of reversed pairs. It checks the two-chain partial order, the complete compatible family, the minimal members, and the integer sum. Its public theorem has type `¬ claim`. [Lean module](../D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.md) · [Frozen state](../Golden/Frozen/state/D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.lean.json)

## Triage

The counterexample refutes the universal claim of Conjecture 5.1. It realizes the vanishing case discussed around Conjecture 5.1. Theorem 5.2 shows that vanishing depends only on the depth-count vector. [Conjecture 5.1 and Theorem 5.2](https://arxiv.org/pdf/2504.20975v1#page=23) · [Issue #44841](https://github.com/the-omega-institute/trureturing/issues/44841)

## ASSUMED-UNVERIFIED

Priority beyond the bounded literature search remains undetermined. [Bibliography note](../Library/Algebra/mitrovic2025linearfunctionposet.md)
