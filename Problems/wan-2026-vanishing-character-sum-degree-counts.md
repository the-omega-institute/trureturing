---
slug: wan-2026-vanishing-character-sum-degree-counts
bibkey: wan2026kloosterman
doi: 10.48550/arXiv.2611.37138
url: https://arxiv.org/pdf/2611.37138v1#page=11
triage: theorem
motivation_gids:
  - D5/S3/CharacterSums/WanDegreeCounts.problem_5_2
---

# Wan's exact-degree counts for vanishing character sums

## Problem

Daqing Wan, *Higher Kloosterman Sums in Finite Semi-Simple Algebras*,
arXiv:2611.37138v1, §5, printed page 11, Problem 5.2, asks:

> Determine Mr (q) for each individual r or its distribution as r varies.

The preceding paragraph defines the count for every degree 0 ≤ r ≤ q−1.
It counts polynomials over the field of size q with original polynomial
degree exactly r and zero sum for the fixed nontrivial standard additive
character. [Source](https://arxiv.org/pdf/2611.37138v1#page=11)

## Motivation

The formula (5.1) gives the total over the paper's degree interval. The
individual degree counts describe how the vanishing polynomials are
distributed across that interval. [Issue #37335](https://github.com/the-omega-institute/trureturing/issues/37335)

## Gap

The bounded source review identified the terminal count in Wan and the
trace/subfield duality and complete weight transform in classical coding
theory. Priority for the all-degree expression in this normalization remains
unverified. [Delsarte](https://doi.org/10.1109/TIT.1975.1055439) · [MacWilliams–Sloane](https://archive.org/details/theoryoferrorcor00macw)

## Route

Keep the labels 0 and q−1 distinct. Take the Frobenius exponent support meeting
0 through r and let d be its size. Each trace word in the image has
p^(m(r+1)−d) polynomial lifts, where q=p^m. The dual support comes from
reflection in q−1, with a zero dual at and above the last cutoff. Extract
the coefficient with q/p occurrences of each symbol from the complete
MacWilliams transform and divide by the dual size p^(q−d). Multiply by the
lift count. This gives the cumulative count U at each cutoff. The degree-zero
count is zero, and each positive-degree count is the difference of consecutive
cumulative counts. The expression is a finite sum whose dual index can be
exponentially large in q.

## Falsifier

A finite field and degree for which the coefficient formula disagrees with
the count by direct polynomial enumeration would falsify the formula.

## Evidence

The theorem uses the absolute trace from the canonical prime-field algebra,
the actual additive-character sum, and the degree of a polynomial before
evaluation. At the last cutoff the single dual word gives the multinomial
in (5.1). The ordinary complex character is obtained by taking the primitive
p-th root exp(2πi/p).

## Triage

The individual exact-degree count route gives an explicit finite expression
for every field size and degree in the published problem.

## ASSUMED-UNVERIFIED

Priority for the exact published-question normalization is unresolved by the
bounded literature review.
