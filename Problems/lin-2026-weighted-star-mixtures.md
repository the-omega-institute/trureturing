---
slug: lin-2026-weighted-star-mixtures
bibkey: lin2026randomsubtreelengths
doi: 10.48550/arXiv.2612.02091
url: https://arxiv.org/abs/2612.02091v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanSequence_eq_cumulative
  - D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanLaw_injective
  - D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarConverse.spanLaw_probability_injective_iff_of_affine
---

# Identifiability of weighted-star mixtures

## Problem

Lin's Section 6.1(4) asks, “Which classes of trees have the property that different distributions of trees always produce different length-sequence distributions?” This dossier treats the weighted-star subcase formulated in issue #38751. [Lin, Section 6.1(4)](https://arxiv.org/pdf/2612.02091v1#page=27) · [Issue #38751](https://github.com/the-omega-institute/trureturing/issues/38751)

Fix a leaf count \(n\ge 3\) and a known strictly increasing palette of \(m\ge 1\) positive pendant lengths. A type is a multiset of \(n\) palette entries, allowing repetitions. Sample a type and uniformly order its distinct leaf vertices. The observation is the joint vector of lengths of the subtree spanning the first \(k\) leaves for \(2\le k\le n\). The subcase asks whether the map from probability mixtures to joint laws is injective for every palette with \(m\le 2n-2\), and whether that bound is exact on positive-step arithmetic progressions.

## Motivation

The question asks which distributions of trees can be recovered from the joint law of one observation sequence. Weighted stars isolate the ambiguity in the first observed sum while retaining the information in all later increments.

## Gap

Lin's Theorem 5.7 gives a nonidentifiable tripod mixture. Remark C.2 supplies the parity construction that specializes to the affine collision. The sharp bounded-palette injectivity result and its exact affine cutoff are repository-derived. [Lin, Theorem 5.7 and Remark C.2](https://arxiv.org/pdf/2612.02091v1)

## Route

The graph span of each prefix of at least two leaves consists of its spokes. Consecutive differences recover the tail lengths after the first-pair sum. In a nonzero signed difference of two mixing masses, choose a support profile maximizing the sum of powers of three of its palette indices. The palette bound forces a repeated or adjacent pair. Any different pair with that sum and the same tail would increase the score, so the chosen reading exposes a nonzero mass.

For the converse, use the pendant indices \(i+\pi(i)\) and push forward the uniform laws on even and odd permutations. Swapping the first two selected permutation images preserves the first-pair sum and the tail on an affine palette. The diagonal profile has only the identity preimage, as follows from the sum of squared index differences, so the two probability mixtures differ.

## Falsifier

An equal-law pair of distinct mixtures on a palette within the bound would contradict the injectivity result. For an affine palette above the bound, injectivity would contradict the verified parity collision.

## Evidence

The sorted profile classifies the weighted stars up to length-preserving graph isomorphism. The graph-span bridge identifies the actual joint observation, and the cutoff theorem works on the subtype of nonnegative masses of total one. The formal parameters use \(n=r+2\). In the paper's model the positive-length assumption holds, and in the affine case a positive start and positive step give positive lengths. [Lin, Sections 1.1 and 6.1(4)](https://arxiv.org/pdf/2612.02091v1)

The source-bound registration audit for the eleven public theorems remains open under issue #38780. [Registration issue #38780](https://github.com/the-omega-institute/trureturing/issues/38780)

## Triage

**Proved for the weighted-star subcase.** Every increasing palette with \(m\le 2n-2\) gives injectivity, including for signed real masses. On positive-step affine palettes the probability-mixture map is injective exactly when \(m\le 2n-2\). The broader tree-class classification in Section 6.1(4) and injectivity for general palettes larger than the bound remain open here.

## ASSUMED-UNVERIFIED

Priority for the exact cutoff remains undetermined beyond the literature search recorded in issue #38751 and the draft. [Issue #38751](https://github.com/the-omega-institute/trureturing/issues/38751) · [Pull request #38784](https://github.com/the-omega-institute/trureturing/pull/38784)
