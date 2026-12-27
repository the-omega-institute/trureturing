---
bibkey: manners2015pyjama
authors: Freddie Manners
year: 2015
title: "A solution to the pyjama problem"
doi: 10.1007/s00222-014-0571-7
url: https://arxiv.org/abs/1305.1514v2
claim: "Lemma 4.2, headed there as related to a lemma of Furstenberg, states that small multiples of the set of all 2^r 3^s are dense up to any prescribed error in the unit interval."
strata_touched:
  - D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales
license: citation-only
triage: anchor
---

# Integers of the form 2^r 3^s are not lacunary

## Verified locator

[Journal DOI](https://doi.org/10.1007/s00222-014-0571-7), Inventiones mathematicae 202 (2015), 239–270.
[Version 2](https://arxiv.org/abs/1305.1514v2), Section 4, Lemma 4.2 and the text between it and Theorem 4.1.

## Statement used

Let S be the set of all 2^r 3^s with r and s nonnegative. Lemma 4.2 says that for every fixed d > 0
and all sufficiently small e > 0 the set e S meets every subinterval of length d of the unit
interval. The proof uses that log 3 / log 2 is irrational. The heading of the lemma calls it related
to Lemma IV.1 of Furstenberg, "Disjointness in ergodic theory, minimal sets, and a problem in
Diophantine approximation".

Theorem 4.1 is Furstenberg's theorem on the closed subsets of the circle that are invariant under
multiplication by 2 and by 3. The text after it says that this theorem holds for every multiplicative
subsemigroup of the positive integers that is not contained in the powers of one integer, and that
Lemma 4.2 is the point of the argument where this property of the semigroup is used.

## Relation to the Lean results

`CloseScales.exists_close_pair` is a variant in terms of pairs of elements of the semigroup. It adds
that the difference of the two elements is divisible by a prescribed integer.
