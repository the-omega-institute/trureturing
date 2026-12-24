---
slug: wirdane-2026-cyclotomic-catalan
bibkey: wirdane2026combinatorial
doi: 10.48550/arXiv.2605.14682
url: https://arxiv.org/abs/2605.14682v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation.result
  - D5/S3/Combinatorics/ArrowThirtyTwoOneThreeCatalan.ncard_avoid132
---

# Wirdane's cyclotomic Catalan conjecture

## Problem

Conjecture 6.6 asserts that whenever μ divides n + 1, the cyclotomic
diagonal `C^(μ)_{n,n}`, with order μ and ω = exp(2πi/μ), equals
binom(n + 1, (n + 1)/μ) divided by μ. On the diagonal, Definition 3.1
includes every 312-avoiding permutation of size n. Definitions 6.1 and 6.2
index the inversion weights by the residue of the larger value. Section 6
specializes each variable to ω. [Conjecture 6.6](https://arxiv.org/pdf/2605.14682v1#page=8) · [Issue #45139](https://github.com/the-omega-institute/trureturing/issues/45139)

## Motivation

The frozen theorem `D5/S3/Combinatorics/ArrowThirtyTwoOneThreeCatalan.ncard_avoid132`
counts the list permutations of a finite set of naturals that avoid 132.
The count is the Catalan number of the set's cardinality. Reversing the
positions of a 132 pattern gives 231, whose inverse is 312. Applied to
rank permutations, the two bijections explain the related unweighted
Catalan count for 312-avoiders.
[Frozen state](../Golden/Frozen/state/D5/S3/Combinatorics/ArrowThirtyTwoOneThreeCatalan.lean.json)

## Gap

The unweighted count supplies no identity for the inversion-weighted sum
at a root of unity. The claimed evaluation requires every admissible
diagonal and root order to satisfy the same formula.

## Route

Partition the inversion pairs by the residue of the larger value, using
one-based values as in the paper. After specializing all variables to ω,
the exponent is the total number of inversions. At size two, list the
identity and the transposition and compare their weighted sum with the
claimed value for order three.

## Falsifier

A pair of natural numbers n, μ with μ dividing n + 1 for which the diagonal
sum at the specified primitive root differs from the binomial expression
suffices to refute the claim.

## Evidence

At n = k = 2 and μ = 3, the two permutations are 12 and 21, with zero and
one inversions. Thus the left side is 1 + ω, while the right side is
binom(3, 1)/3 = 1. The complex exponential exp(2πi/3) is a nonzero primitive
cube root. The source's size-two diagonal also appears in Example 5.5
before specialization. [v1, p. 7](https://arxiv.org/pdf/2605.14682v1#page=7)

The Lean theorem `D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation.result`
checks this witness and proves the literal negation of the universal claim.

## Triage

The theorem target is the negation of the named universal statement in
Conjecture 6.6. Issue #45139 concerns that diagonal specialization.

## ASSUMED-UNVERIFIED

The standing assessment is bounded to the preregistration's literature
search. Priority over work outside that search remains unverified.
