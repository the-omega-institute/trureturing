---
slug: kang-kim-kim-seo-2026-bijective-enumeration
bibkey: kang2026avoiding
doi: 10.48550/arXiv.2612.03228
url: https://arxiv.org/abs/2612.03228v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/InversionSeq/ClassCPaths
---

# Remark 4.4 of Kang, Kim, Kim and Seo

## Problem

“Another natural problem is to find bijective proofs of Theorem 4.1 and Corollary 4.3.” For each natural length n and distinct-entry count m in the range m ≤ n ≤ 2m, give a bijective proof of the unranked formula. For each natural rank t ≤ n − m, give a bijective proof of the ranked formula on its specified rank fibre. Use the paper’s binomial convention at n = m = t = 0. [Versioned source, p. 11](https://arxiv.org/pdf/2612.03228v1#page=11)

## Motivation

The paper derives the two formulas from generating functions. A finite equivalence realizes the summands and the factor m + 1. The frozen Class-C continuation result illustrates preservation of labels by a sequence-to-path correspondence for a different avoidance class.

## Gap

The paper supplies the recursive path encoding and the two numerical identities. Remark 4.4 asks for the finite maps giving these identities. Issue #46280 scopes this request to both fixed-m formulas. [Issue](https://github.com/the-omega-institute/trureturing/issues/46280)

## Route

Recover a legal path by removing successive maxima, and reverse all three insertion cases. Group the corresponding strictly positive block words by their actual south-step counts. Retain the start index in the rotation equivalence. Within each group, pair negative labels with distinct excluded positive labels and cancel the common family to obtain an equivalence with surviving labels. Count the vertical-position and south-position tags and the surviving ballot labels. Each source sequence carries a mark in Fin(m + 1).

## Falsifier

Failure of either inverse law or of preservation of length, distinct entries, or specified rank disproves the proposed correspondence. Check that both sides are empty outside the source bounds, that the eligible zero-length fibres are singletons, and that the negative label family is empty when the subset size is zero.

## Evidence

The marked equivalences `rankedSequenceLabels`, `unrankedSequenceLabels` and `sequenceLabelsEquiv` give inverse maps to the unsigned labels. The cardinalities are `rankedSequenceCount` and `unrankedSequenceCount`. The division by m + 1 follows from the marked factor. [Equivalences and counts](../Blueprint/D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.md) · [Versioned source, pp. 10–11](https://arxiv.org/pdf/2612.03228v1#page=10)

## Triage

Keeping the cyclic start index handles periodic words. The unsigned labels arise from a ballot reflection followed by cancellation of a common finite family. Simplifying the double sums over m is a separate question in the same remark.

## ASSUMED-UNVERIFIED

The issue’s literature search was bounded. Priority beyond the sources documented in that issue remains unverified. [Issue](https://github.com/the-omega-institute/trureturing/issues/46280)
