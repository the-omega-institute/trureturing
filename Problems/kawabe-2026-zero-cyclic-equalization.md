---
slug: kawabe-2026-zero-cyclic-equalization
bibkey: kawabe2026zerocyclicequalization
doi: 10.48550/arXiv.2612.05172
url: https://arxiv.org/abs/2612.05172v1
triage: theorem
motivation_gids:
  - D5/S1/Words/ZeroCyclicEqualization/KawabeMaximum.worstCase_zeroCyclicCost
---

# Exact worst-case cost of zero-cyclic equalization

## Problem

Kawabe asks for an exact formula in §8 of *Asymptotically Sharp Bounds
for Zero-Cyclic Equalization of Binary Words*. For positive length n,
take two binary words of length n and the same weight. An insertion
vector prescribes the number of zeros to insert after each original
position and is applied to both words. The cost of the pair is the least
sum of entries of a vector that makes the resulting words cyclic
rotations of each other. The question asks for the maximum pair cost
at each n. [Version 1, Definition 3.1 and §8](https://arxiv.org/pdf/2612.05172v1#page=16)

## Motivation

Corollary 6.3 leaves a gap between the quarter-square lower and upper
bounds. The exact maximum is floor((n − 2)²/4), with subtraction in the
integers, for all positive n. Lengths one, two and three have maximum zero.

## Gap

[Registration #40434](https://github.com/the-omega-institute/trureturing/issues/40434)
identifies the all-length result as a tier 2 target and records searches
of both cyclic-equalizability terms, the published literature and the
repository. The searched sources gave feasibility and upper bounds and
the balanced lower family. The exact formula was
`not-found-in-searched-scope`.

## Route

The minimum-cost integral flow models one common insertion vector.
Identical words and pairs with at most one zero or at most one one
have zero cost. For distinct words with p ≥ 2 zeros and w ≥ 2 ones,
if either extremal height has no common one anywhere at that height,
gap overlap gives the upper bound (p − 1)(w − 1). In the other case,
the residual potential and cyclic ordering of a full-range path give
p(w − 2). Both bounds have factors summing to n − 2. For n ≥ 4,
the balanced choice p = floor(n/2) attains the quarter-square bound
via the explicit pair and common vector from the lower family.

## Falsifier

Any eligible pair requiring a greater cost, or any positive length at
which all pairs cost less than the proposed maximum, refutes the formula.
The upper bounds and the attaining pair rule out both possibilities.

## Evidence

`D5/S1/Words/ZeroCyclicEqualization/KawabeMaximum.worstCase_zeroCyclicCost`
is the Lean endpoint for all positive lengths. The exact original
position correspondence is preserved by the insertion-to-flow equivalence.

## Triage

Tier 2 external question. The Lean result settles the all-length
maximum. For fixed p and w at least two it also gives the exact maximum
(p − 1)(w − 1) in the range p ≥ w − 1. The remaining fixed-weight range
and insertion of both symbols are open in this delivery.

## ASSUMED-UNVERIFIED

The bounded literature search does not establish publication priority
or exclude an independent proof outside the searched scope.
