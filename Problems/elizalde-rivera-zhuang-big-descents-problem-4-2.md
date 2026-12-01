---
slug: elizalde-rivera-zhuang-big-descents-problem-4-2
bibkey: elizalderiverazhuang2024bigdescents
doi: 10.1007/s00026-026-00805-1
url: https://arxiv.org/html/2408.15111v2#S4.Thmthm2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Nonnesting/NonnestingBasicRoyalIncBlocks.avoids_has_inc_blocks
  - D5/S3/Combinatorics/Nonnesting/NonnestingBasicRoyalIncConverse.incBlocks_avoids
---

# Big descents for length-three avoidance bases of size at least three

## Problem

Problem 4.2 asks for the distribution of big descents on the permutations of length n avoiding every member of a set of at least three patterns from the six permutations of length three. For every such set P and all natural n and k, determine the number of those permutations having exactly k adjacent descents of gap at least two. The empty word contributes once at n = k = 0. [Section 4.1, Problem 4.2](https://arxiv.org/html/2408.15111v2#S4.Thmthm2)

## Motivation

For the class avoiding 132 and 213, skew sums of increasing consecutive blocks turn the forbidden triples into restrictions on block sizes and positions. The value gap at each boundary depends on the two adjacent block sizes.

## Gap

The source treats forbidden sets of size one or two before posing Problem 4.2. Issue #20101 records the exact statement and a bounded literature screen. [Issue #20101](https://github.com/the-omega-institute/trureturing/issues/20101)

## Route

Give priority to bases containing both 123 and 321, then to those containing 231 and 312, then to those containing 132 and 213. The first case has a finite table through length four. The second has score zero and counts the underlying avoiders via value complementation. The third sums a recurrence over the allowed block counts and sizes with weight one at an adjacent pair of sizes whose sum is at least three. The remaining eight bases give the same distribution, with two avoiders of score zero and n minus two of score one at lengths n at least two.

## Falsifier

An eligible basis, length, and score at which the recurrence or case formula differs from the exact fibre cardinality would refute the proposed description.

## Evidence

`D5/S3/Combinatorics/BigDescents/DistributionAssembly.problem42_distribution_set` gives a finite representative of each eligible set and identifies the cardinality of every frequency fibre with the corresponding explicit coefficient.

## Triage

The theorem gives the full source distribution in coefficient form for every eligible basis.

## ASSUMED-UNVERIFIED

Worldwide priority and later complete resolutions remain unverified.
