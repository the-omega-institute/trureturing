---
slug: allagan-et-al-2026-sharp-adjunction
bibkey: allaganetal2026choicenumber
doi: null
url: https://arxiv.org/abs/2612.00371v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation
---

# Allagan et al. Conjecture 8.3 on sharp adjunction

## Problem

Conjecture 8.3 (Sharp adjunction), arXiv:2612.00371v1, §8:

> Let \(\mathcal{A}\) be a finite indexed family of \(s\)-sets and let \(D\) be a set of \(d\) colors, where \(0\le d\le s\) and \(s\ge1\). If \(\mathcal{A}^+\) is obtained by adjoining \(D\) and \(t=d/s\), then \(W_s(\mathcal{A}^+)\ge\(1-e^{-t}\)W_s(\mathcal{A})\).

The weight from §1 sums \(s^{-|T|}\) over the inclusion-minimal hitting sets
\(T\). It uses the original \(s\) after adjunction. The family may repeat a
list, and \(D\) may introduce colours. [Versioned statement](https://arxiv.org/html/2612.00371v1#S8.Thmtheorem3)

## Motivation

Section 8 uses the proposed factor to derive bounds by restoring lists to a
disjoint subfamily. Proposition 7.10 gives the bound and its limiting
sharpness for pairwise disjoint old lists. [Preregistration #38223](https://github.com/the-omega-institute/trureturing/issues/38223)

## Gap

Lemma 7.9 supplies the factor \(t/(1+t-1/s)\) for \(t>0\). The conjecture
requires the stronger exponential factor on overlapping families as well.
The scoped arXiv, Crossref and repository searches recorded in #38223
found no earlier settlement. [Preregistration #38223](https://github.com/the-omega-institute/trureturing/issues/38223)

## Route

Take \(s=d=3\) and append \(012\) to the eight lists
(034,135,245,345,236,146,346,056), with each string denoting a set.
The old inclusion-minimal hitting sets are the triples
(034,056,135,146,236,245,345,346,356,456) and the quadruples (0123,0124).
After adjunction the first six triples and both quadruples remain, and
there are no new minimal hitting sets. The weights are \(32/81\) and
\(20/81\), giving ratio \(5/8\). Since \(e^{-1}<3/8\), that ratio is strictly
below \(1-e^{-1}\).

## Falsifier

The witness requires eight old lists and one appended list, each of size
three, complete hitting-set counts for both families, and a strict
inequality. Minimality is checked by deleting each single colour. If a
proper subset hit every list, deleting any one colour outside that subset
would also leave a hitting set.

## Evidence

The Lean module at
`D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.lean`
states the conjecture as `claim : Prop` and proves `result : ¬ claim`.
It quantifies over (n,s,d), a list of finite subsets of `Fin n`, and the
appended finite subset. Relabel the union of all used colours into `Fin n`.
An unused colour cannot occur in a minimal hitting set, so relabelling
preserves the sets and weights. The proof checks all \(2^7\) subsets for
each family, evaluates the weight sums over the rationals and casts to the
reals. Mathlib's `Real.exp_neg_one_lt_d9` supplies the exponential bound.

## Triage

The universal conjecture is refuted at \(s=d=3\). Four of the old minimal
triples miss \(012\) entirely, and adjunction introduces no minimal sets to
replace them. The example has ratio strictly above the lower factor \(3/5\)
from Lemma 7.9, and the old lists overlap. The optimal factor for overlapping
families and the proposed downstream bounds remain unverified here.

## ASSUMED-UNVERIFIED

Global literature completeness and priority remain unverified.
