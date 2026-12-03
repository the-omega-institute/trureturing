---
slug: petojevic-tamura-2026-collatz-prime-comparison
bibkey: petojevictamura2026collatzprimes
doi: 10.48550/arXiv.2611.39424
url: https://arxiv.org/abs/2611.39424v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/PetojevicTamura/Result.problem144OriginalSupremum
---

# Prime density for bounded finite-defect Collatz invariance

## Problem

Aleksandar Petojević and Shunya Tamura ask in Problem 14.4 of arXiv:2611.39424v1 to “Remove the Riemann hypothesis from Theorem 12.53.” For each fixed nonnegative cutoff, they ask whether the supremum of $|\pi_G(x)/\pi(x)-F_G(x)/x|$ tends to zero as the real variable $x$ tends to infinity. The supremum ranges over subsets of the positive integers whose symmetric difference with their inverse image under the shortcut Collatz map is finite and has maximum at most the cutoff. The map sends even $n$ to $n/2$ and odd $n$ to $(3n+1)/2$. The empty defect has maximum zero. The integer count $F_G(x)$ and both prime counts use the inclusive endpoint $x$. [Problem 14.4](https://arxiv.org/html/2611.39424v1#S14.Thmtheorem4) · [Definition 5.1](https://arxiv.org/html/2611.39424v1#S5.Thmtheorem1) · [Formalization issue](https://github.com/the-omega-institute/trureturing/issues/38603)

## Motivation

The supremum asks for one threshold at each cutoff and tolerance that applies to every eligible set. The density-zero and density-one cases for a fixed set already follow from Theorem 12.42 and its application to the complement. The question includes sets of intermediate density. [Theorem 12.42](https://arxiv.org/html/2611.39424v1#S12.Thmtheorem42)

## Gap

Theorem 12.53 gives the limit from classical RH. Its use of RH enters through the short-interval estimate needed by the prime comparison. The formal construction uses the repository's frozen `D5.S3.Zeros.GRH.riemannHypothesis : RiemannHypothesis` to put each open-strip zeta zero on the critical line in `SelbergPort.re_half`. Applying Theorem 12.53 to the frozen RH theorem already entails the stated limit. The gap addressed here is the Lean reconstruction of that deduction. [Theorem 12.53](https://arxiv.org/html/2611.39424v1#S12.Thmtheorem53)

## Route

The signed-state survival and residue estimates control the exceptional fraction. A uniform dyadic sieve bounds its prime weight. The finite zero-count and Gaussian mean bounds, with the left-line decay and formula, give the Selberg mean-square estimate. Smoothing and prime normalization then give a real threshold that works for every eligible set. The empty eligible set bounds the supremum from below, and the uniform estimate at half the target tolerance bounds it from above.

## Falsifier

To disprove the limit, exhibit a fixed nonnegative cutoff and a positive tolerance such that for every real threshold there is a larger real input and an eligible set with discrepancy at least that tolerance. Eligibility can be tested by the membership equivalence $n\in G\leftrightarrow T(n)\in G$ for every positive integer $n$ above the fixed cutoff.

## Evidence

`Result.problem144OriginalSupremum` proves the formal limit, with statement identity `sha256:9a23f854b9e7183afed0ff574421af4990327566f058b57667742f28474e8cb6`. `Result.problem144Original` supplies the common threshold, with statement identity `sha256:e1fd506b108d3309c9c9505ea04f37907616ca6805c978e51f41c186b0261e9e`. Both compiled declarations use `Classical.choice`, `Quot.sound` and `propext`. [Production proof](https://github.com/the-omega-institute/trureturing/pull/38813)

## Triage

The uniform estimate gives the full formal supremum limit at every fixed cutoff, including zero. For each eligible set the discrepancy therefore tends to zero. Its upper and lower relative densities among primes agree with its respective upper and lower natural densities.

## ASSUMED-UNVERIFIED

The preregistration credits the source-level deduction from Theorem 12.53 and the frozen RH theorem. Its bounded literature screen identified the published conditional theorem and short-interval results at different scales. Worldwide priority and completeness of that search remain unverified. [Literature screen](https://github.com/the-omega-institute/trureturing/issues/38603)
