---
slug: gonzalez-robert-hussain-ward-white-2025-problem-1
bibkey: gonzalezroberthussainwardwhite2025primecf
doi: 10.1016/j.jmaa.2026.130827
url: https://arxiv.org/abs/2507.17167v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation.result
---

# Single-digit trimming of adjacent prime products

## Problem

Problem 1 asks whether a deterministic function $\sigma\colon\mathbb N\to\mathbb R_{>0}$
can give both
$S'_{n,2}/\sigma(n)\to d$ in measure and
$(S'_{n,2}-M'_{n,2})/\sigma(n)\to\kappa$ almost everywhere,
where $d$ and $\kappa$ are positive real constants. Both limits use Lebesgue
measure on the irrational points of $(0,1)$.
[arXiv v1, §7.1](https://arxiv.org/html/2507.17167v1#Thmprob011)

## Motivation

The sum contains $n$ products and ends at $a'_n a'_{n+1}$. The printed
trim subtracts the largest of the first $n$ single selected digits. The
two limits may have different constants.
[Definitions](https://arxiv.org/html/2507.17167v1#S7.Ex217)

## Gap

The paper's Theorem 1.8 gives a recurrence criterion for large products.
The related prime-digit results and unrestricted trimmed laws cited in
the preregistration leave the two-limit question with this single-digit
trim unresolved in the searched literature. [Issue #39889](https://github.com/the-omega-institute/trureturing/issues/39889)

## Route

The scale is $A_n=n(\log\log n)^2$ for $n\ge3$. The Lebesgue measure of
$S'_{n,2}>400A_n$ is eventually at most $1/4$. Positive convergence in
measure to $d$ bounds any proposed normalization by $800A_n/d$
eventually. For each positive integer multiple of $A_n$, the sum of the
actual two-digit event masses on odd lengths diverges. Bounded distortion
of the Gauss cylinders transfers this divergence to infinitely many
excursions for Lebesgue-almost every point.

## Falsifier

When the next product is positive, the increase in the largest single
digit is at most half the new product. The trimmed sum therefore has
arbitrarily large jumps relative to the reference scale. Positive finite
convergence of the proposed trimmed quotient would give an eventual upper
bound for those jumps at the same scale.

## Evidence

The settling declaration is `PrimeDigitProducts.result` in
`D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation.lean`.
The measure on irrationals agrees with restricted Lebesgue measure on
$(0,1)$ since the excluded rationals are countable.

## ASSUMED-UNVERIFIED

The journal version's wording has not been verified.

## Triage

The conflict comes from a single large product contributing more than the
single-digit trim can cancel. The largest-product trimmed limit and the
stronger infinite-limsup claim under every admissible normalization remain
open in this formalization.
