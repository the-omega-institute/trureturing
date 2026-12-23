---
slug: oeis-a400093-superpolynomial
bibkey: shentu2026a400093
doi: null
url: https://oeis.org/A400093
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SubsetSums/ShentuCounts.superpolynomial
---

# Do Shentu’s subset counts grow faster than every power?

## Problem

Buyun Shentu writes in [OEIS A400093, revision 11, line 13](https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A400/A400093.seq),
“Conjecture: a(n)/n^d tends to infinity for every fixed d > 0.”
Lines 5 and 6 prescribe the seed 1, 2, 3. Each later term counts the
subsets of earlier positions whose weights sum to the index.

### Statement echo

| Source clause | Lean declaration | Interpretation |
| --- | --- | --- |
| Subsets of positions | `shentu`, `value` | Equal weights at distinct positions give separate choices. |
| Every fixed positive power | `superpolynomial` | The exponent d ranges over all positive real numbers. |
| Tends to infinity | `superpolynomial` | For every real B there is a positive N such that B n^d < a(n) for every n ≥ N. |

## Motivation

[Issue 46564](https://github.com/the-omega-institute/trureturing/issues/46564)
asks how growth can follow from a recurrence in which a large count becomes
a large new weight. We use the small weights to make many independent choices
and the other weights to complete any choice to the desired sum.

## Gap

The [linear bound](oeis-a400093-shentu-subset-counts.md) alone gives no such
asymptotic estimate. We also need a uniform upper bound on short prefix sums
and a way to avoid gaps in the sums of the remaining positions.

## Route

Write S(j) for the total weight of the first j positions. The balance equation
for the coefficient row identifies the mass parameter in the earlier proof
with S(j). Thus 3 a(j+1) ≤ S(j) and 4(j+1) ≤ S(j) for j ≥ 16.
The first sixteen weights each fit the previous total plus one. This proves
by adjoining one position at a time that all integer sums from zero to S(j)
occur.

Fix a real z strictly between zero and one. For every M the product of
1+z^a(i) over 1 ≤ i ≤ M is at most exp(7+1/(1−z)). Indeed, from i = 8
onward a(i) > i, so a geometric series bounds the tail of the sum of z^a(i).
For 4 ≤ i ≤ M each subset counted by a(i) occurs in the product at degree i.
These families are disjoint across i. Since z^i ≥ z^M, we obtain

    S(M) z^M ≤ 9 + exp(7+1/(1−z)).

Choose an integer D > d+1 and take z with z^(2D) > 1/2. When
2^k ≤ n < 2^(k+1), put M = 16 + 2D(k+1). The quantity 2^k z^M grows
geometrically, so S(M) ≤ n for all sufficiently large k. Then M ≤ n−1.

Keep the first sixteen positions. In each subsequent pair through M keep
the heavier position, breaking ties by position, and leave the other free.
At every complete pair boundary the retained weight is at least half the
original total. If the total before the pair is S, the two new weights
are at most S/3 and 4S/9 respectively. Thus whichever is retained fits
the interval of sums already available. Keep every position after M
through n−1. The retained positions still cover an interval from zero
to at least S(n−1)/2 ≥ n.

Every subset of the free positions weighs at most n and hence admits a
completion to n. Intersecting a completion with the free positions
recovers the choice. This gives at least 2^(D(k+1)) subsets. For n > B
this exceeds B n^d because B n^d < n^(d+1) ≤ n^D ≤ 2^(D(k+1)).

## Falsifier

A fixed d > 0 and a real B with arbitrarily large n satisfying
a(n) ≤ B n^d would refute the assertion. The proof produces a threshold
for every such pair.

## Evidence

In [ShentuCounts.lean](../D5/S3/Combinatorics/SubsetSums/ShentuCounts.lean),
`prefixBounds` supplies the overlap condition, `choices` proves surjectivity
by intersection, and `lower` propagates the coverage argument.
The weighted estimate `upper` enters `cutoff` and then `conclusion`.
The public theorem `superpolynomial` applies these lemmas to the specified sequence.

## Triage

| Finding | Evidence | Scope |
| --- | --- | --- |
| The conjectured limit holds. | `superpolynomial` | All real d > 0 and all real B, including nonpositive B. |
| No adjacent ratio estimate is required. | `prefixBounds` | The bound compares the next weight with the entire preceding sum. |

## ASSUMED-UNVERIFIED

The searches in issue 46564 do not establish priority. No asymptotic
equivalent or monotonicity claim is made here.
