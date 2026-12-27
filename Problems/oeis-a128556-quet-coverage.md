---
slug: oeis-a128556-quet-coverage
bibkey: quet2007a128556
doi: null
url: https://oeis.org/A128556
triage: theorem
motivation_gids:
  - D5/S3/Arith/Divisors/QuetCoverage.result
---

# Does Quet’s sequence reach every positive integer?

## Problem

[Leroy Quet, OEIS A128556, revision 13](https://raw.githubusercontent.com/oeis/oeisdata/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A128/A128556.seq), lines 5–6.
Start with one. At each step take the smallest unused positive multiple
of the number of divisors of the preceding term. Is the sequence a
permutation of the positive integers?

### Statement echo

| Source clause | Lean declaration | Interpretation |
| --- | --- | --- |
| First term | `seq 0` | Positions start at zero. |
| Eligible multiple | `candidate` | Positive, divisible by the last count, absent through the current index. |
| Least choice | `result` | Each selected term is at most every eligible multiple. |
| Permutation | `result` | Every positive integer occurs. The exclusion clause gives uniqueness. |

## Motivation

The [Lean4Human formulation](https://github.com/lean4human/L4H-20261227-084300-6B38-QuetDivisorCountMultipleCoverage) asks for a sequence satisfying
all three requirements simultaneously. See [issue 47610](https://github.com/the-omega-institute/trureturing/issues/47610).

## Gap

Small values of the divisor function allow a large range of multiples
to be visited. The frequent count can vary with the size of the prefix.
One therefore needs a way to force the same specified integer despite
this variation.

## Route

For a sufficiently large prime p put P equal to two raised to p minus one.
The divisor bound with exponent one sixteenth bounds the counts in
the first P^10 positions by P. Some count b occurs at least P^9 times.
This exhausts its first P^9 multiples, since every time the count occurs
it consumes a member of that list if one remains.

Take the first P^3 multiples of b. In each prime factorization round
each exponent up to the next power of two minus one. The adjusted
integer divides the square of its input, hence is at most P^8.
It is still a multiple of b, so it has appeared. Every input yielding
this integer divides it. Thus each output has at most P preimages.
Among at least P^2 distinct outputs some divisor count occurs at least
P times. That count is a power of two at most P and therefore divides P.
This forces P and then its divisor count p.

Infinitely many prime terms force all even integers. Powers of two
then force each prime power. For each prime p the terms q^(p−1) as q
ranges over primes force every multiple of p.

## Falsifier

A missed positive integer would contradict the final coverage clause.
A smaller unused eligible multiple at any position would contradict
the minimality clause at that position.

## Evidence

The declaration `D5.S3.Arith.Divisors.QuetCoverage.result` combines the initial condition, the
greedy recurrence and coverage. The divisor estimate comes from
`D5.S3.Arith.Divisors.DivisorSubpower.card_divisors_subpower`.

## Triage

| Scope | Status | Mechanism |
| --- | --- | --- |
| Every positive integer | Proved | Repeated counts force complete initial intervals of multiples. |
| First occurrence times | No sharp bound claimed | The power estimates only supply sufficient thresholds. |

## ASSUMED-UNVERIFIED

Literature completeness remains unverified. The OEIS entry still asks
the question. Searches of arXiv and Crossref did not identify a proof.
OpenAlex rate limited the search.
