---
slug: alanazi-et-al-2026-odd-a-partition-parity
bibkey: alanazi2026inequalities
doi: 10.48550/arXiv.2611.38934
url: https://arxiv.org/abs/2611.38934v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/OrdinaryEulerProduct
---

# The odd Convention (A) clause of Alanazi et al. Conjecture 10.1

## Problem

> In Convention (A), inequality (1.15) holds for all odd n > 15.

Inequality (1.15) is $q_{ed}^{ou}(n)>q_{od}^{eu}(n)$. Both counts exclude
part one and require a nonempty, distinct lower block. Every lower part
is smaller than every upper part. Upper parts may repeat, and the upper
block may be empty. The lower-even count uses even distinct lower
parts and unrestricted odd upper parts. The lower-odd count uses odd
distinct lower parts and unrestricted even upper parts. [Conjecture 10.1, p. 18](https://arxiv.org/pdf/2611.38934v1#page=18)

## Motivation

The comparison asks how the parity bias changes when the Convention (BW)
families lose their pure upper-block partitions. Euler products encode
fixed-length weighted-gap counts and allow a direct comparison.

## Gap

Theorem 1.12 proves (1.15) at odd weights above seven under Convention
(BW). Remark 10.2 explains the correction needed for Convention (A).
The exact-title and arXiv version searches found no proof of this clause
in the checked sources. The citation-index query returned HTTP 429.
[Odd clause preregistration](https://github.com/the-omega-institute/trureturing/issues/38035)

## Route

At odd weight $2m+1$, fixed block sizes give weighted-gap bijections
after the lower staircase is removed. The difference of the two counts
is a sum of signed coefficients over paired lengths $2h-1$ and $2h$.
For $h\ge2$ an even-length surplus at index $\lfloor h/2\rfloor$
absorbs the unpaired pure-odd boundary term. At $m\ge8$ the second
group offsets the first group and gives strictness, using an extra
contribution from the third group at $m=11$.

## Falsifier

An odd $n>15$ with lower-even cardinality less than or equal to
lower-odd cardinality would refute the clause. The membership
correspondence also requires the pure lower-block case to be included
and the pure upper-block case to be excluded.

## Evidence

`AlanaziOdd.published` compares subtype cardinalities of actual
`Nat.Partition n` for each odd `n > 15`. `PublishedFamily` uses an
existential lower-part condition and explicit opposite parity.
[Lean comparison](../D5/S3/Combinatorics/Partitions/AlanaziOddPartitionParity.lean)

## Triage

### What the settlement shows

- Proved by `D5/S3/Combinatorics/Partitions/AlanaziOddPartitionParity.published`.
  The paired length groups give a strict surplus on the full odd range.
- At weight 3, the only partition without a part equal to 1 is `(3)`.
  It belongs to the lower-odd family with an empty upper block. The
  lower-even family is empty, so the strict inequality fails with counts
  $(q_{ed}^{ou}(3),q_{od}^{eu}(3))=(0,1)$.
- The source reports failure of strictness at odd weights 9, 11 and
  15. Equation (10.2) in the paper expresses the same odd clause as a
  bound on the Convention (BW) surplus after subtracting the pure
  upper-block correction. [Remark 10.2](https://arxiv.org/pdf/2611.38934v1#page=18)

## ASSUMED-UNVERIFIED

The literature search establishes a bounded result. Exhaustive priority
and the separate even-weight questions are outside this capsule.
