---
slug: cohen-rider-riehl-wang-hu-2026-index-two
bibkey: cohenriderriehlwanghu2026patternrecurrence
doi: null
url: https://arxiv.org/abs/2612.00880v1
triage: theorem
motivation_gids:
  - D5/S1/Words/DoubleOccurrence/IndexTwoCount.conjecture_6_1
---

# Cohen-Rider, Riehl and Wang Hu, Conjecture 6.1

## Problem

Tristan Cohen-Rider, Manda Riehl and Kaelin Wang Hu, *Pattern Recurrence
Indices of Double Occurrence Words*, arXiv:2612.00880v1, Section 6,
Conjecture 6.1, equation (2), states

> For every integer $n\geq 3$, the number of leximin DOWs of size $n$ with pattern recurrence index two is
> $a_{n,2}=\frac{7}{3}n^{3}-6n^{2}-\frac{7}{3}n+10$.

A double occurrence word uses a positive-integer alphabet and contains exactly
two copies of each occurring letter. A repeat or return reduction deletes
two disjoint nonempty contiguous blocks in the same or reversed order,
respectively. The pattern recurrence index is the minimum number of
reductions to the empty word. Leximin is the lexicographically least
representative in each class under relabeling of symbols. [Versioned source](https://arxiv.org/html/2612.00880v1#S6.Thmtheorem1)

### Statement echo

| Article | Lean |
| --- | --- |
| Every integer $n\ge 3$ | `n : ℕ` with `3 ≤ n` |
| Each of $n$ letters occurs twice | `OccursTwice w` and `w.length = 2 * n` |
| Positive labels and one word per relabeling class | `Leximin w` uses positive labels in order of first occurrence |
| Contiguous equal or reversed blocks | `Reduces` factors the list and compares the two nonempty blocks |
| Minimum reduction length is exactly two | `IndexTwo w` supplies two steps and excludes a single step. Two steps imply the word is nonempty |
| Exact number of such words | `Nat.card` of the qualifying subtype equals the cubic with common denominator 3 |

## Motivation

Section 6 reports the frequencies $12,54,140,284,500,802,1204$ at sizes
3 through 9. Inserting a repeat or return pair into an index-one word
gives a cubic upper bound on descriptions. Several descriptions can give
the same word up to relabeling, so counting descriptions alone does not
give the coefficient of the cubic.

## Gap

The required count must account exactly for equivalent constructions and
cover every size at least three. The endpoint gives a bijective count
using maximal paired intervals.

## Route

Match the positions of each letter. Two neighboring positions join when
their mates are neighboring and they belong to distinct letters. The
maximal joined intervals pair under the mate map. At index two, a first
deletion can be enlarged to a whole maximal pair, leaving a single repeat
or return. Deleting its two intervals creates at most two positional
adjacencies, so at most two new mate-edge orbits can connect the surviving
original pairs. The original word consequently has two, three or four
maximal pairs.

Contract the paired intervals and record the slot pairing, lengths and
orientations. The contraction and expansion with first-occurrence labels
are inverse. A valid template initially has zero joined boundaries between
slots and permits deletion of a pair leaving one maximal pair. At each
boundary the test uses only the distinction between singleton and long
lengths and the orientation of the long pairs.

| Pairs | 0 long | 1 long | 2 long | 3 long | 4 long |
| --- | --- | --- | --- | --- | --- |
| 2 | 1 | 8 | 10 | 0 | 0 |
| 3 | 4 | 32 | 56 | 28 | 0 |
| 4 | 4 | 24 | 50 | 44 | 14 |

For a template with $b$ pairs and $l>0$ long pairs, the extra lengths above
the minimum contribute a multiset count. It is zero for $n<b+l$ and
otherwise equals $\binom{n-b-1}{l-1}$. If $l=0$, there is one allocation
exactly when $n=b$. The weighted sum gives $12$ and $54$ for $n=3,4$.
For $n=k+5$ it is $140+144k+72\binom{k}{2}+14\binom{k}{3}$. Expanding
gives the displayed formula, with a nonnegative numerator divisible by 3
for every $n\ge 3$.

## Falsifier

A verified size $n\ge 3$ with a class count different from the stated
cubic would refute the conjecture. The bijection and the evaluation of its
cardinality establish equality throughout that range.

## Evidence

The finite enumeration produces 27, 405 and 8,505 typed matchings before
acceptance. Pairing slot zero and recursing on its complement gives an
enumeration without duplicates. Kernel decisions evaluate the table, and
the length allocation and polynomial proofs account for the unbounded
size parameter.

## Triage

The theorem gives the exact universal count and a finite description of
every qualifying class, with lengths as the only unbounded parameters.

## ASSUMED-UNVERIFIED

Coverage of later citing literature is incomplete. The count here is for
index exactly two.
