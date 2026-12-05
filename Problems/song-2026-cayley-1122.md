---
slug: song-2026-cayley-1122
bibkey: song2026cayley
doi: 10.48550/arXiv.2612.04388
url: https://arxiv.org/abs/2612.04388v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.result
---

# The 1122 component of Song's Problem 10.2

## Problem

> Determine Cay(1122), Cay(1221) and Cay(1212).

This dossier concerns Cay(1122). A Cayley word uses every letter of an initial interval of positive integers. The empty word is included. An occurrence of 1122 consists of four strictly increasing positions with values $a,a,b,b$ and $a<b$. [Song, arXiv v1, Problem 10.2](https://arxiv.org/html/2612.04388v1#S10.Thmtheorem2)

## Motivation

By Lemma 2.5, the exponential generating function of a linear-order species determines the species up to isomorphism. Thus the all-length count determines the 1122 component in that sense. [Song, arXiv v1](https://arxiv.org/html/2612.04388v1)

## Gap

Song gives the length-five count in Remark 8.6. Fixed-alphabet word tables and automata permit unused letters. Inversion by support size can turn fixed-alphabet counts into Cayley counts, but the sources checked in the planning issue leave the closed function to determine. [Planning issue](https://github.com/the-omega-institute/trureturing/issues/40001)

## Route

Delete every copy of the maximum. The reduced word and the set of its surviving positions determine the inverse. Once the first repeated old letter appears, at most one inserted maximum can follow it. Counting the admissible sets by the length of the distinct prefix gives a recurrence. Weight the contributions with a repeat by the two divided powers on either side of the first repeat. Splitting the insertion by whether it lowers or preserves the old threshold gives a formal integral equation. The all-distinct stratum contributes $1/(1-x)$. Solving the equation uses degree induction, reflection of the threshold, and coefficientwise polynomial integration.

## Falsifier

A degree $n$ with a different rational coefficient would disprove the formula. At that degree one can enumerate the surjections onto initial alphabets, discard those with four increasing positions of values $a,a,b,b$ for $a<b$, and compare the count divided by $n!$ with the coefficient obtained by truncating the formal inverse and exponential.

## Evidence

For $c_n$ the number of avoidance words of length $n$, the declaration `Song1122.avoidanceEGF_eq_paperEGF` proves in $\mathbb{Q}[[x]]$
$$
\sum_{n\ge0} c_n\frac{x^n}{n!}
=\frac12\left(1+\frac{1}{1-x}\exp\left[
(1-x/2)\int_0^1\frac{x\,du}{1-x-x^2u(1-u)}
\right]\right).
$$
Here the inverse has constant coefficient one and integration is on each polynomial coefficient in $u$. The argument to the formal exponential has constant coefficient zero. The count on the left uses the original Cayley-word and occurrence definitions. [Lean source](../D5/S3/Combinatorics/Permutation/Cayley/Song1122Solution.lean)

## Triage

The coefficient identity gives the 1122 component up to species isomorphism by Song's Lemma 2.5. The paper derivation evaluates the integral by completing the square, giving an arctangent, and determines the analytic radius $2(\sqrt{2}-1)$. Those analytic consequences and the 1221 and 1212 components lie outside this formal result.

## ASSUMED-UNVERIFIED

Completeness of the literature search is unverified.
