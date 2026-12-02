---
slug: svinin-2026-forward-gcd
bibkey: svinin2026laurent
doi: null
url: https://arxiv.org/abs/2611.02309v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.result
---

# Svinin's forward gcd conjecture

## Problem

Section 6 of *On a certain system of discrete equations with the Laurent
property* conjectures that the gcd in its integer example has the form
2^ε(n) for nondecreasing nonnegative integer exponents.
The complete forward statement is registered in [#27000](https://github.com/the-omega-institute/trureturing/issues/27000).

| Source clause | Lean counterpart |
| --- | --- |
| Initial triples (1, 1, 2) and (1, 1, 3) and both equations (0.2) with coefficients (4, 2, 1, 4) | IsSourcePair |
| Every forward index including zero and positive rational coordinates | IsSourcePair on functions from the naturals to the rationals |
| Existence of the forward solution | First conjunct of claim |
| Integrality of every term of every source pair | Reduced denominators equal one in claim |
| Ordinary integer gcd and a nonnegative, nondecreasing exponent | g on the integral values and both exponent clauses in claim |

## Motivation

The conjecture links the arithmetic of two coupled recurrences to the
growth of a single prime exponent.

## Gap

Section 6 displays nine gcd values and states the two conjectured
properties. The preregistration records the literature search and its scope.

## Route

The rational ratio map alternates between two residue classes modulo 8
every five steps. Factored identities give both the 2-adic valuations of
the ratio and the valuations after adding 4. The resulting period gives
explicit quadratic formulas for each component valuation.

The original updates give the first five terms in each component. The
preserved ratio integral is 39/2, which gives the Somos-5 coefficients
14 and 87. The scalar reduction supplies the terms at index 5 for the
integrality induction.

For an odd prime other than 7, invertibility of the determinant 14
excludes a first common zero by descent through adjacent zeros. A
polynomial identity in earlier terms cancels possible odd divisors of
each update's denominator. Modulo 7 the reduction of the integer prefix
agrees with a 36-periodic all-unit solution. The two equations and both
nonvanishing conditions are checked on every cyclic index, including
wraparound, and unit divisors make each subsequent update unique in the
field. Together with the 2-adic
valuations, these facts prove integrality by induction. The gcd has
only its 2-adic factor and its exponent is the minimum of the two
valuation formulas.

## Falsifier

A positive forward source pair with a term of reduced denominator
greater than one, a gcd with an odd prime divisor, or a drop in the
2-adic gcd exponent would falsify the corresponding universal clause.

## Evidence

The two Lean declarations are
`D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.result` and
`D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.chart_transition`.

## Triage

### What the settlement shows

- **Proved.** For the fixed positive forward example, the rational source
  pair exists, each component is integral at every natural index, and the
  ordinary integer gcd is a power of two with nondecreasing exponent. The
  result is `D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.result`.
- **Proved.** The transition and both valuation lists hold for every
  positive rational input in the stated residue classes modulo 8. The
  result is `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.chart_transition`.
  The factored identities use only the residue and positivity hypotheses.
- **Open here.** Other initial data and coefficients require separate
  arguments for entry into a chart, denominator cancellation and prime
  exclusion. The forward scope settles the Section 6 conjecture for the
  stated example.

## ASSUMED-UNVERIFIED

The literature search in the preregistration is bounded. Priority is
unverified.
