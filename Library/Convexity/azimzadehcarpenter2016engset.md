---
bibkey: azimzadehcarpenter2016engset
authors: Parsiad Azimzadeh and Tommy Carpenter
year: 2016
title: Fast Engset computation
doi: 10.1016/j.orl.2016.02.011
url: https://arxiv.org/abs/1511.00291v5
claim: "Conjecture 8 asks whether the Engset function given by the finite real limits of the stated quotient is convex on [0, ∞) for every integer pair 0 < m < N and real alpha > 0."
strata_touched:
  - D5/S3/Analytic/Engset/Conjecture8
license: citation-only
triage: anchor
---

# Fast Engset computation

## Verified locator

Parsiad Azimzadeh and Tommy Carpenter, *Fast Engset computation*,
*Operations Research Letters* 44(3), 313–318 (2016).
DOI 10.1016/j.orl.2016.02.011.
The fixed source is https://arxiv.org/abs/1511.00291v5.
The Engset formula, removable-pole remark and parameter convention appear
on PDF p. 2. Section 6, PDF p. 6, states Conjecture 8.
Lemma 2 concerns the half-line beginning at the removable pole.
Lemmas 9–11 on PDF pp. 6–8 give the terminating hypergeometric form,
translation and coefficient-ratio monotonicity.
[DOI](https://doi.org/10.1016/j.orl.2016.02.011) · [Formula and scope](https://arxiv.org/pdf/1511.00291v5#page=2) · [Conjecture 8](https://arxiv.org/pdf/1511.00291v5#page=6) · [Lemma 11](https://arxiv.org/pdf/1511.00291v5#page=8)

## Mathematical correspondence

The natural parameters in Lean represent the source's positive integer
counts with the same strict bounds. The source fraction is interpreted
along the domain on which both denominators are nonzero. Its finite
limits include the removable pole at P = 1 − 1/alpha when alpha ≥ 1
and the point P = 0 for every allowed alpha.

The source's own Lemma 11 gives the ratio method after translating the
polynomial and taking the ratio H'/(yH)'. Its coefficients have the
required weak ordering and the final coefficient of H' is zero.
Karp and Sitnik's Lemma 1 gives the unequal-index pairing used for the
derivative numerator. The last pair yields positive curvature in the
Engset case. Discrete log-concavity also supplies independent general
routes through survivor probabilities or matched-mean geometric convex
order. These are attributions for the general methods.
[Karp–Sitnik, Lemma 1](https://arxiv.org/pdf/0902.3073v1#page=10) · [Saumard–Wellner, Theorem 4.1(a)](https://arxiv.org/pdf/1404.5886) · [Marsiglietti–Melbourne, Theorem 2.3](https://arxiv.org/pdf/2205.08293v4)
