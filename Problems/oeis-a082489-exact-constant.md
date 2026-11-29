---
slug: oeis-a082489-exact-constant
bibkey: phuc2026a082489
doi: null
url: https://oeis.org/A082489
triage: theorem
motivation_gids:
  - D5/S3/AnalyticClosure/OeisA082489ExactConstant.result
---

# The exact leading constant of OEIS A082489

## Problem

For every $n\in\mathbb N$, set $a_n=\sum_{k=0}^n\prod_{j=0}^4\binom{n+jk}{k}$.
Write $P(d)=(d-1)^5-3125d^4$ and $Q(d)=-72d^4+225344d^3+49360d^2+561d-193$.
There is a unique real $d>1$ satisfying $P(d)=0$. For every such $d$, the
constant $C(d)=\sqrt{Q(d)/\pi^4}/100$ is positive and
$n^2 a_n/d^n\to C(d)$ through the natural numbers.

## Motivation

The binomial local Gaussian, finite tail and lattice-sum estimates supply
the analytic ingredients for the five sample sizes $n+jk$ that share a
summation index.

## Gap

OEIS revision 40 records the exact constant as a conjecture, backed by
reported numerical agreement. The preregistration identifies the original
formula and the scope of the literature readings. [OEIS revision history](https://oeis.org/history?seq=A082489) · [Issue #35600](https://github.com/the-omega-institute/trureturing/issues/35600)

## Route

The equation in $r=1/d$ is strictly decreasing on $[0,1]$ and changes sign.
At $x=(d-1)/(d+4)$, the five binomial probability weights telescope to
$d^{-n}$. The first mass dominates the product and controls the tail outside
$|k-nx|\le n^{7/12}$. In the window the five moving local estimates have
vanishing variance and exponent corrections uniformly in $k$. The resulting
Gaussian lattice sum gives $\sqrt{5}(1+4x)/(20\pi^2x^2)$. The polynomial identity
$d^2Q(d)-(d-1)(d+4)^2=-8(9d+2)P(d)$ and the growth equation identify the
positive branch with $C(d)$.

## Falsifier

A different growth root, an altered coefficient, a missing factor or boundary
index, or a limit restricted to a subsequence would break the correspondence
to the target. An earlier source-equivalent exact settlement would supersede
the bounded literature finding.

## Evidence

The exact result is `D5/S3/AnalyticClosure/OeisA082489ExactConstant.result`.
The application of the frozen estimates uses the natural sample sizes and the
real normalization in the stated limit.
The source-bound Reg registration validates the four information-escape slots
for this theorem.

## Triage

Tier 1 external OEIS conjecture. The admission basis is
`open-problem-resolution` under the bounded literature qualification.

### What the settlement shows

The leading constant follows from the joint central window of the five
binomial masses and exact polynomial reduction. The proof includes every
natural index in the definition of the sum and establishes the full limit.
The statement has no convergence-rate or family-wide conclusion.

## ASSUMED-UNVERIFIED

Worldwide literature completeness and priority are unverified.
