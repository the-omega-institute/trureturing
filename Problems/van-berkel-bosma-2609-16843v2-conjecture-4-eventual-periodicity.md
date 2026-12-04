---
slug: van-berkel-bosma-2609-16843v2-conjecture-4-eventual-periodicity
bibkey: vanberkelbosma2026sumfree
doi: 10.48550/arXiv.2609.16843
url: https://arxiv.org/pdf/2609.16843v2#page=3
triage: theorem
motivation_gids:
  - D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.classification
---

# Eventual periodicity in Van Berkel–Bosma Conjecture 4

## Problem

Daan van Berkel and Wieb Bosma state the following in Section 1, printed
page 3 of *On t-sumfree sequences*, arXiv:2609.16843v2. The scope is the
first clause of Conjecture 4, quoted here.
[Version 2, Section 1](https://arxiv.org/pdf/2609.16843v2#page=3)

> For every d ≥ 3 the 3-sumfree sequence S₁,₍d−1₎,₍2d−1₎ is ultimately periodic

Here d runs over natural numbers. After the three seeds, each term is the
least greater integer unavailable as a sum of three distinct earlier terms.
Ultimate periodicity means that for each d ≥ 3 there are natural numbers
q > 0 and N such that, for every n ≥ N, n is in the sequence exactly when
n + q is in it. This includes d = 3 and d = 5. The paper's two exceptions
apply to its separate numerical assertion.

## Motivation

At these seeds the gap between the second and third seeds is d and the sum
of the first two seeds is d. The general-family theorem requires that sum
to be at least d + 1. The unrestricted folklore assertion is Conjecture 5
in v2. [Version 2, Section 1](https://arxiv.org/pdf/2609.16843v2#page=3)

## Gap

Conjecture 4 also proposes the least parameters (d + 3, d, 8d − 1) outside
d = 3 and d = 5. At d = 4 it predicts (7, 4, 31). The exact tail contains
29 + 27j and omits 60 + 27j for every natural j, so shift 31 fails beyond
every cutoff. The least parameters are (7, 3, 27). The all-parameter
follow-up asks for the complete range and least periods across all d ≥ 3.
[Single counterexample](https://github.com/the-omega-institute/trureturing/issues/37695) · [Classification preregistration](https://github.com/the-omega-institute/trureturing/issues/37695#issuecomment-7401184474)

## Route

Above the third seed, the proposed set is the complement of the sums of
three distinct members. For d ≥ 6, explicit head and tail triples cover
every omitted interval, and sum bounds exclude all accepted values. The
three small cases give finite coverage and exclusion certificates. The
largest cyclic gap occurs in one phase, so every positive eventual gap
period preserves that phase. The gap entering the first block differs
from the preceding cyclic gap and rules out every earlier onset. An
eventual membership shift sends consecutive late entries to consecutive
entries and induces a gap period.

## Falsifier

A natural d ≥ 3 and a value whose membership disagrees with the range
below would refute the classification. A positive eventual gap period
indivisible by p, an onset earlier than k, or a positive eventual
membership shift indivisible by m would refute the corresponding
minimality claim.

## Evidence

| d | Least gap onset k | Least gap period p | Least characteristic modulus m |
|---|---:|---:|---:|
| 3 | 5 | 1 | 5 |
| 4 | 7 | 3 | 27 |
| 5 | 13 | 10 | 104 |
| ≥ 6 | d + 3 | d | 8d − 3 |

For d = 3 the head is {1, 2, 5, 6, 7} and the first block is {11}.
For d = 4 the head is {1, 3, 7, 8, 9, 10, 15} and the first block is
{29, 35, 36}. For d = 5 the head is
{1, 4, 9, 10, 11, 12, 13, 19, 37, 45, 46, 72, 79} and the first block
is {80, 81, 114, 115, 116, 123, 149, 150, 158, 176}. In each case the
range consists of the head and all nonnegative translates of its first
block by multiples of m.

For d ≥ 6 the range contains {1, d − 1, 4d − 1}, the inclusive interval
[2d − 1, 3d − 2], and every translate q(8d − 3) + [2d − 2, 3d − 3]
with q ≥ 1.

For the zero-based gap sequence, a positive P works from index K exactly
when K ≥ k and p divides P. A positive q preserves characteristic
membership eventually exactly when m divides q. From each entry index
i ≥ k, advancing p entries adds m. Taking q = m in the positive-shift
equivalence gives the eventual periodicity asserted in the quoted clause.
[Frozen theorem and Blueprint](../Blueprint/D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.md)

## Triage

The periodicity assertion is proved throughout the authors’ stated family.
The printed numerical conjunction fails at d = 4 and at every d ≥ 6.
Indeed, 8d − 3 does not divide 8d − 1 for d ≥ 6, so the printed modulus
fails even as a nonminimal eventual shift. The classification also gives
the minima at the two parameters excepted from the printed formula.
[Version 2, Section 1](https://arxiv.org/pdf/2609.16843v2#page=3)

## ASSUMED-UNVERIFIED

The correspondence between the paper's sequence and the Lean definition
is a reading of the source and the construction. The archive records this
version of the problem. Completeness of the subsequent literature search
is unverified.
