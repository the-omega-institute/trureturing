---
slug: kalinin-2025-gaussian-higher-power-congruence-refutation
bibkey: kalinin2025wolstenholme
doi: 10.48550/arXiv.2504.07978
url: https://arxiv.org/abs/2504.07978v1
triage: theorem
motivation_gids:
  - D5/S3/ArithUnits/PrimeModInverse.prime_not_dvd_is_unit
---

# Kalinin's Gaussian higher-power congruence at exponent 25

## Problem

Conjecture 1, display (5), asserts that for every integer `k ≥ 1` and prime `p > 17`,
the sum of `(n+mi)^(-k)` over `1 ≤ n,m < p` with `gcd(p,n²+m²)=1` vanishes
modulo `p^e` in the Gaussian integers, where `e = 4 − ((k−1) mod 4)`.
A separate paragraph suggests a possible restriction `p > ck` for some absolute
constant `c`. The witness tests the displayed assertion and is excluded by
that restriction whenever `c ≥ 29/25`. [Conjecture 1, p. 6](https://arxiv.org/pdf/2504.07978v1#page=6)

## Motivation

The frozen `PrimeModInverse.prime_not_dvd_is_unit` motivates the unit
condition on the norm. The Gaussian argument uses coprimality to obtain
the inverse modulo the full prime power.

At `k = 25` the conjecture predicts vanishing modulo the fourth power. The
witness at `p = 29` gives a nonzero Gaussian residue whose two coordinates
are multiples of `29³`. [Issue #45322](https://github.com/the-omega-institute/trureturing/issues/45322)

## Gap

Jiang and Sun's Theorem 1.1 implies a related `k = 28` obstruction modulo
`29`, since in the split case every nonzero field value occurs 26 times and
its inverse 28th power is 1. The target here is the exact `k = 25` obstruction
modulo `29⁴`. [Theorem 1.1, p. 2](https://arxiv.org/pdf/2504.12242v1#page=2)

## Route

The norm formula gives the inverse of each admitted Gaussian integer in
the quotient by `29⁴ = 707281`. Evaluations at the two square roots
`±34522` of −1 send the 728-term sum to `97556` and `463391`,
respectively. Solving the two linear equations yields the Gaussian
residue `634114 + 73167i`.

## Falsifier

An incorrect square root, an invalid inverse for an admitted term, or a
disagreement with a certified row sum would invalidate the corresponding
certificate step.

## Evidence

The Lean result `D5/S3/ArithSums/KalininGaussianHigherPowerRefutation.result` has type
`¬ claim`. Its supporting proofs verify the inverse in the Gaussian quotient
and check the modular row certificates by kernel reduction. The result's
axiom closure is `propext`, `Classical.choice`, and `Quot.sound`.

## Triage

The result refutes the displayed congruence at `p = 29, k = 25`. The
possible absolute-constant restriction remains a separate question.

## ASSUMED-UNVERIFIED

Publication priority for the exact exponent-25 certificate remains unverified.
