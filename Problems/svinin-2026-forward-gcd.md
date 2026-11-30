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

## Gap

Section 6 displays nine gcd values and states the two conjectured
properties. The preregistration records the literature search and its scope.

## Route

The rational ratio map alternates between two residue classes modulo 8
every five steps. Factored identities give both the 2-adic valuations of
the ratio and the valuations after adding 4. The resulting period gives
explicit quadratic formulas for each component valuation.

For an odd prime other than 7, invertibility of the determinant 14
excludes a first common zero by descent through adjacent zeros. A
polynomial identity in earlier terms cancels possible odd divisors of
each update's denominator. Modulo 7 the reduction of the integer prefix
agrees with a periodic all-unit solution. Together with the 2-adic
valuations, these facts prove integrality by induction. The gcd has
only its 2-adic factor and its exponent is the minimum of the two
valuation formulas.
