---
slug: gilman-2026-arborescence-variance
bibkey: gilman2026arborescences
doi: 10.48550/arXiv.2612.00800
url: https://arxiv.org/abs/2612.00800v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation.result
---

# Gilman's joint arborescence variance rate

## Problem

Pico Gilman, *Ratios of Bounds on Arborescences*, arXiv:2612.00800v1, §3, p. 14 asks:

> What can one say about the variance of f(G) as functions of n,m? In particular, is the variance Θ(min(m,n)⁻¹)?

The target is the second sentence. The p. 4 convention allows any relative growth rate. Its joint interpretation asks for positive constants c and C and a single threshold N such that both bounds c/min(m,n) ≤ Var(f(G)) ≤ C/min(m,n) hold for every positive even n,m ≥ N. The law is uniform on labeled Eulerian orientations of K_{n,m}. The observable counts inward spanning arborescences rooted at the left vertex labeled zero and multiplies by (2/m)^(n−1)(2/n)^(m−1). [Notation](https://arxiv.org/pdf/2612.00800v1#page=4) · [Question 3.4](https://arxiv.org/pdf/2612.00800v1#page=14)

## Motivation

The source's asymptotic first moment and vanishing variance motivate asking for a rate uniform in the two dimensions.

## Gap

The bounded literature search accompanying the tier-one preregistration found no resolution in the checked sources. Creed–Cryan treat a different random graph ensemble. Citation-index coverage is incomplete. [Issue #38672](https://github.com/the-omega-institute/trureturing/issues/38672)

## Route

The directed matrix-tree identity and a block determinant express the normalized count as a Gram determinant. The uniform law transfers to independent balanced rows conditioned on their column sums being zero. For each positive even m, the conditional estimate supplies arbitrarily large positive even n with variance at most 2/m².

## Falsifier

Given a proposed lower constant c > 0 and common threshold N, take a positive even m ≥ N with 2/m < c. The estimate gives an even n ≥ m with variance at most 2/m² < c/min(m,n).

## Evidence

`ArborescenceVarianceRefutation.claim` states the joint rate and `ArborescenceVarianceRefutation.result` proves its literal negation. `BipartiteArborescence.normalized_inward_count` supplies the count-to-determinant identity for either root part.

## Triage

The failure comes from allowing asymmetric growth. The first sentence's broader variance question and the equal-side rate remain open.

## ASSUMED-UNVERIFIED

- The four-slot Reg audit for `BipartiteArborescence.normalized_inward_count` is pending. The missing evidence is a compiled `Contract.Registration` and its current source binding. [Registration #38722](https://github.com/the-omega-institute/trureturing/issues/38722)
- The source literature search is bounded to the sources recorded in issue #38672. It does not establish global publication priority.
- The equal-side variance rate and the first sentence of Question 3.4 are outside this refutation.
