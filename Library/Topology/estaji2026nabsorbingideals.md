---
bibkey: estaji2026nabsorbingideals
authors: Ali Akbar Estaji
year: 2026
title: "n-absorbing ideals of rings of continuous functions I: minimal primes, common zero sets, and non-z ideals"
doi: null
url: https://arxiv.org/html/2611.26977v1#S6
claim: "Problem 6.1 asks whether a non-z n-absorbing ideal of C(X) is a finite intersection of one n-absorbing z-ideal with principal ideals."
strata_touched:
  - D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation
  - D5/S3/Arith/PrimeIdeals/EstajiZeroSetCriterion
license: citation-only
triage: anchor
---

# Estaji Problem 6.1

## Verified locator

Ali Akbar Estaji, [arXiv:2611.26977v1, §6, Problem 6.1](https://arxiv.org/html/2611.26977v1#S6). The zero-set and absorption definitions are in §§1–2. The exact-version HTML is the locator.

## Scope

The ambient ring is \(C(X,\mathbb R)\) for Tychonoff \(X\). The source asks about an arbitrary positive order \(n\), used on both ideals. The production `claim` existentially chooses one positive \(n\) and then universally quantifies over \(X\) and \(I\), while `result` rules out that closed proposition. The proposed equality has one \(n\)-absorbing \(z\)-ideal and a finite family of principal ideals, with no absorption hypothesis on those principal ideals. The whole ring is the empty intersection of principal factors. The request for a simple counterexample gives no criterion that orders all counterexamples by simplicity.

Corollary 5.5 gives the \(P\)-space boundary for existence of non-\(z\) absorbing ideals. Proposition 5.7 concerns principal ideals that are themselves \(n\)-absorbing. The nonrepresentation argument on \(\mathbb R\) handles principal factors without that hypothesis.

## Problems 6.2 and 6.3

Estaji's Problems 6.2 and 6.3 ask for the same zero-set criterion for the z-closure of an existing finite principal intersection with \(Q\). Problem 6.2 takes \(Q\) to be an \(n\)-absorbing \(z\)-ideal presented as a prime intersection. Problem 6.3 asks for the criterion without first-countability. The witness definition of z-closure is in §2. [arXiv:2611.26977v1, §6](https://arxiv.org/html/2611.26977v1#S6)

For any topological space \(X\), any \(z\)-ideal \(Q\) of \(C(X,\mathbb R)\), and any finite family \(f_i\), the criterion is \(\bigcup_i Z(f_i)\subseteq\bigcap_{h\in Q}Z(h)\). It includes the empty family. The pointwise membership argument uses the witness \(h\prod_i f_i\). [Shared settlement](https://github.com/the-omega-institute/trureturing/issues/36544#issuecomment-7287899720)
