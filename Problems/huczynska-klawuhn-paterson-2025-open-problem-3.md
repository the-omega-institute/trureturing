---
slug: huczynska-klawuhn-paterson-2025-open-problem-3
bibkey: huczynskaklawuhnpaterson2025intersection
doi: 10.48550/arXiv.2510.04675
url: https://arxiv.org/abs/2510.04675v2
triage: theorem
motivation_gids:
  - D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.openProblem3
---

# Mean non-hitting indices for random projective samples

## Problem

Open problem 3 asks for the constant $C$ in the asymptotic mean
$Cq(q-1)/2$, first for random $(q+1)$-point sets in $PG(2,q)$ and
then for the sets $S_f$ from functions $f\colon\mathbb F_q\to\mathbb F_q$.
The two models use the uniform distribution on unordered sets of the
given size and the uniform distribution on all functions, respectively.
The order $q$ tends to infinity through prime powers. [Primary text, §5, p. 34](https://arxiv.org/pdf/2510.04675v2#page=34)

## Motivation

The reported experimental ratio is about $0.735$. A projective
non-hitting index counts all lines with empty intersection. The function
sample includes $[0:1:0]$ in addition to the graph, so every vertical
line and the line at infinity meets it. [Primary text, pp. 2–3 and 34](https://arxiv.org/pdf/2510.04675v2#page=2)

## Gap

The issue's literature screen covered arXiv:2605.23644v2 and
arXiv:2610.28541v1. It found different sampling models or extremal
secant questions in those works. [Issue #43783](https://github.com/the-omega-institute/trureturing/issues/43783) · [First comparison](https://arxiv.org/abs/2605.23644v2) · [Second comparison](https://arxiv.org/abs/2610.28541v1)

## Route

Sum the indicators of line avoidance and take expectations. With
$N=q^2+q+1$, the complement of each projective line has $q^2$ points.
For the point-set law the avoiding samples are exactly the
$(q+1)$-subsets of that complement. For the function law the $q^2$
lines of the form $y=ax+b$ are the only possible misses. A uniform
function avoids any fixed one by choosing among $q-1$ values at each
of its $q$ inputs.

The point-set avoidance probability is the product over $0\le i\le q$
of $(q^2-i)/(N-i)$. For $q\ge 2$ its factors lie between
$1-1/(q-1)$ and $1-1/(q+1)$. The two bounding powers with exponent
$q+1$ tend to $e^{-1}$. The function avoidance probability
$(1-1/q)^q$ tends to the same value. Dividing the line counts $N$
and $q^2$ by $q(q-1)/2$ gives factors tending to $2$.

## Falsifier

A discrepancy in either count of avoiding samples would invalidate
the corresponding mean formula. In the function model, counting a
line through $[0:1:0]$ as external would change the probability law.

## Evidence

`D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.exactMeans` establishes
the rational means
$N\binom{q^2}{q+1}/\binom{N}{q+1}$ and $q^2(1-1/q)^q$.
`D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.openProblem3` gives
both normalized limits along any family of finite fields with orders
tending to infinity. The finite probability laws come from the frozen
`D5/S3/Arith/Congruence/ConditionalComparison/FiniteProbability` module.
The escape audit for `exactMeans` awaits a faithful source-bound
registration for the two finite means.
[Audit issue #43791](https://github.com/the-omega-institute/trureturing/issues/43791)

## Triage

Tier 1. The exact symbolic counts and the without-replacement product
estimate provide the mathematical content for admission. [Issue #43783](https://github.com/the-omega-institute/trureturing/issues/43783)

### What the settlement shows

- Proved in `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.exactMeans`.
  Both means follow from the individual probabilities of missing one line.
  The projective point-set count uses only the numbers of points and lines
  and the size of each line complement.
- Proved in `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.openProblem3`.
  The two sampling laws give the same leading constant, $2/e$.
- Open here. The question's motivation concerning gaps in the non-hitting
  spectrum calls for information beyond the first moment. The paper asks
  about those gaps separately in Open problem 2. [Primary text, §5, p. 34](https://arxiv.org/pdf/2510.04675v2#page=34)

## ASSUMED-UNVERIFIED

Priority beyond the literature screen cited above remains unverified.
