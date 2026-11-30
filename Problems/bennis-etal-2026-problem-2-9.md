---
slug: bennis-etal-2026-problem-2-9
bibkey: bennis2026specialelements
doi: 10.48550/arXiv.2603.18890
url: https://arxiv.org/abs/2603.18890v1
triage: theorem
motivation_gids:
  - D5/S3/ArithUnits/SVonNeumannRegular.svnr_add_iff_sunit_pair
---

# Bennis–Bouziri–Kumar–Singh Problem 2.9

## Problem

> When is S-vnr(R) closed under addition? In other words, when is it a subring of R?

A necessary and sufficient condition is that every sum of two
$S$-invertible elements is $S$-von Neumann regular.
[Problem 2.9](https://arxiv.org/html/2603.18890v1#S2.Thmthm9)

## Motivation

The regular set already contains zero and one and is closed under
negation and multiplication. Theorem 2.16 gives a four-summand test
under the additional hypothesis that $2$ is $S$-invertible.

## Gap

Sufficiency of the two-summand test must hold for arbitrary commutative
unital rings and multiplicative submonoids, including those in which
$2$ is unavailable as an $S$-invertible element.

## Route

Use a common multiplier $d\in S$ for two regular elements $a,b$.
Scaled idempotents $e=ap$ and $f=bq$ give relative units
$a+d-e$ and $b+d-f$ with complementary factors whose products equal
$d^2$. Multiply the regularity equation for their sum by $ef$ and
combine it with the individual equations on $e(d-f)$ and $(d-e)f$.
This produces a regularity witness for $a+b$.

## Falsifier

A ring and multiplicative submonoid where all sums of two $S$-invertible
elements are regular but some sum of regular elements fails regularity
would refute sufficiency. The reverse direction follows from inclusion
of the $S$-invertible elements in the regular set.

## Evidence

The additive and subring criteria are expressed by
`svnr_add_iff_sunit_pair` and `svnr_subring_iff_sunit_pair` in
`D5/S3/ArithUnits/SVonNeumannRegular`.
[Source note](../Library/ArithUnits/bennis2026specialelements.md)

## Triage

Theorem. The condition applies to the full ring and submonoid quantifiers
of the problem.

## ASSUMED-UNVERIFIED

Priority for the unrestricted two-summand criterion remains unverified.
