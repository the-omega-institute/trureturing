---
slug: archer-laudone-conjecture-5-6-k4
bibkey: archer2024fundamental
doi: 10.48550/arXiv.2407.06338
url: https://arxiv.org/abs/2407.06338v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/FundamentalBijection/ThetaCube.result
---

# The Fourth-Iterate Formula in Archer–Laudone Conjecture 5.6

## Problem

Kassie Archer and Robert P. Laudone, *Pattern avoidance and the fundamental bijection*,
arXiv:2407.06338v1, Section 5, Conjecture 5.6, propose
`F_σ^4(x) = 1/(1 − x − x² − 2x⁴ − x⁵ − x⁶)` for each `σ ∈ {231, 312}`.
The coefficient of `x^n` counts permutations of `[n]` that avoid `σ` and are fixed by the
fourth iterate of the fundamental bijection `θ`.

## Motivation

The analogous third-iterate formula holds for both patterns by
`D5/S3/Combinatorics/FundamentalBijection/ThetaCube.result`.

## Gap

The third-iterate enumeration leaves the fourth-iterate formula as a separate question.
The preregistration reports that none of the four citations it checked treats the
fixed-point enumeration. [Issue #11300](https://github.com/the-omega-institute/trureturing/issues/11300)

## Route

Enumerate permutations of `[6]` and test each length-three subsequence for pattern 231. For
each avoider, test equality with its fourth iterate. Extract coefficients through degree
six after multiplying the proposed generating function by its denominator.

## Falsifier

Any count of fixed 231-avoiders of size six different from 26 refutes the formula.

## Evidence

The finite search gives 25 at size six for pattern 231. The denominator gives the required
coefficients 1, 1, 2, 3, 7, 13, 26 in degrees zero through six.

## Triage

`theorem` applies to the fourth-iterate formula for both specified patterns.
The contradiction for 231 determines the truth of the joint assertion.

## ASSUMED-UNVERIFIED

The formulas for 312 and for 231 with the `−x⁶` term removed from the denominator
remain unverified for all sizes in this calculation.
