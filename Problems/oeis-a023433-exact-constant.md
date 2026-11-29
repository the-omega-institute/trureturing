---
slug: oeis-a023433-exact-constant
bibkey: phuc2026a023433
doi: null
url: https://oeis.org/A023433
triage: theorem
motivation_gids:
  - D5/S3/AnalyticClosure/OeisA023433ExactConstant.result
---

# The exact leading constant of OEIS A023433

## Problem

The coefficients $a_n=[z^n]A(z)$, indexed by $n\in\mathbb N$, are specified by
$z^3A^2-(1-z+z^3+z^4)A+1=0$. The growth parameter is the unique real root $d>2$ of
$P(d)=d^5-2d^4+d^3-d^2-2d-1=0$. The conjecture gives the limit of $n^{3/2}a_n/d^n$
as the positive constant $\sqrt{(d^4-2d^3+5d^2+d)/\pi}/2$.

## Motivation

The exact prefactor determines the positive leading term on the scale
$d^n/n^{3/2}$ stated for the generalized Catalan sequence.

## Gap

Revision 31 cites agreement with 101 digits for the exact prefactor.
The algebraic generating function and numerical agreement leave the
precise limit to be proved. [Pinned export](https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A023/A023433.seq) · [Issue #35697](https://github.com/the-omega-institute/trureturing/issues/35697)

## Route

The discriminant factors as $(1-z^3)((1-z)^2-z^3(1+z)^2)$. Its unique zero of
smallest modulus is $r=1/d$, and it is simple. Under $z=ru$, removing $1-u$
leaves a zero-free polynomial on a larger disk. The Taylor coefficients of the
normalized analytic square root of that polynomial decay geometrically.
Stirling's limit determines the weighted coefficients of the Catalan
square-root series. A summable majorant passes the limit through convolution.
The coefficient shift by three and the identity modulo $P$ give the proposed
amplitude.

## Falsifier

A different formal-series equation, index offset, dominant zero, or amplitude
would break correspondence to revision 31. An earlier exact settlement would
supersede the bounded literature finding.

## Evidence

`D5/S3/AnalyticClosure/OeisA023433ExactConstant.result` proves the literal
formal-series equation, uniqueness of its real formal-series solution and
of the growth root above $2$, strict positivity of the stated constant, and
the limit along all natural indices.

## Triage

Tier 1 external OEIS conjecture. The admission basis is
`open-problem-resolution` under the bounded literature qualification.

### What the settlement shows

The dominant square-root factor controls the full natural-index limit.
The algebraic reduction of the amplitude uses the growth-root relation
and the strict positivity of the reduced discriminant.

## ASSUMED-UNVERIFIED

Worldwide literature completeness and priority are unverified.
